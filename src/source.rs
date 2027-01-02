use std::path::Path;
use std::sync::Arc;

use crate::span::Span;

/// What a byte that is not part of a UTF-8 character is added to for the character it is read as:
/// one for private use, that no name can have and that is no blank or operator. It is a single
/// UTF-16 unit, which is what the elements of a string and the columns of a line are counted in.
const PRIVATE_USE: u32 = 0xE900;

/// The text of the file at `path`. Each byte that is not part of a UTF-8 character is read as a
/// character of its own, so a file saved in Latin-1 can be checked. So is each byte of one of
/// these characters, and two strings with different bytes stay different.
pub fn read_text(path: impl AsRef<Path>) -> std::io::Result<String> {
    std::fs::read(path).map(decode)
}

/// [`read_text`] of a module, without a byte order mark at its start.
pub fn read_module(path: impl AsRef<Path>) -> std::io::Result<String> {
    let text = read_text(path)?;
    Ok(match text.strip_prefix('\u{feff}') {
        Some(rest) => rest.to_string(),
        None => text,
    })
}

fn decode(bytes: Vec<u8>) -> String {
    match String::from_utf8(bytes) {
        Ok(text) if !text.contains(is_private) => text,
        Ok(text) => with_private(text.as_bytes()),
        Err(error) => with_private(error.as_bytes()),
    }
}

fn with_private(bytes: &[u8]) -> String {
    let mut text = String::with_capacity(bytes.len());
    for chunk in bytes.utf8_chunks() {
        for character in chunk.valid().chars() {
            if is_private(character) {
                let mut written = [0; 4];
                let bytes = character.encode_utf8(&mut written).bytes();
                text.extend(bytes.map(private));
            } else {
                text.push(character);
            }
        }
        text.extend(chunk.invalid().iter().copied().map(private));
    }
    text
}

fn is_private(character: char) -> bool {
    (PRIVATE_USE..PRIVATE_USE + 0x100).contains(&u32::from(character))
}

fn private(byte: u8) -> char {
    char::from_u32(PRIVATE_USE + u32::from(byte)).unwrap_or(char::REPLACEMENT_CHARACTER)
}

#[derive(Clone)]
pub struct Source {
    text: Arc<str>,
    name: Arc<str>,
    line_starts: Vec<u32>,
    wide_chars: Vec<(u32, u32)>,
    tab_stops: Vec<(u32, u32)>,
}

impl Source {
    pub fn new(name: impl Into<Arc<str>>, text: impl Into<Arc<str>>) -> Self {
        let text: Arc<str> = text.into();
        let line_starts = compute_line_starts(&text);
        let wide_chars = compute_wide_chars(&text);
        let tab_stops = compute_tab_stops(&text);
        Self {
            text,
            name: name.into(),
            line_starts,
            wide_chars,
            tab_stops,
        }
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    pub fn line_col(&self, offset: u32) -> (usize, usize) {
        let offset = offset as usize;
        let line = self
            .line_starts
            .partition_point(|&start| (start as usize) <= offset)
            .saturating_sub(1);
        let line_start = self.line_starts.get(line).copied().unwrap_or(0) as usize;
        let col = offset.saturating_sub(line_start);
        (line + 1, col + 1)
    }

    pub fn line_char_col(&self, offset: u32) -> (usize, usize) {
        let (line, _) = self.line_col(offset);
        let line_start = self.line_starts.get(line - 1).copied().unwrap_or(0) as usize;
        let column = self
            .text
            .get(line_start..offset as usize)
            .map_or(0, |prefix| prefix.chars().count());
        (line, column + 1)
    }

    /// The 0-based column of `offset` as SANY counts it to align junction-list
    /// bullets: in UTF-16 code units, a tab advancing to the next multiple of 8.
    pub fn layout_column(&self, offset: u32) -> u32 {
        let (line, _) = self.line_col(offset);
        let line_start = self.line_starts.get(line - 1).copied().unwrap_or(0);
        let (start, column) = self
            .tab_stops
            .partition_point(|&(end, _)| end <= offset)
            .checked_sub(1)
            .and_then(|last| self.tab_stops.get(last))
            .filter(|&&(end, _)| end > line_start)
            .copied()
            .unwrap_or((line_start, 0));
        column + (offset - start)
            - (self.wide_excess_before(offset) - self.wide_excess_before(start))
    }

    fn wide_excess_before(&self, offset: u32) -> u32 {
        let index = self.wide_chars.partition_point(|&(end, _)| end <= offset);
        index
            .checked_sub(1)
            .and_then(|i| self.wide_chars.get(i))
            .map_or(0, |&(_, excess)| excess)
    }

    pub fn line_text(&self, line: usize) -> &str {
        if line == 0 || line > self.line_starts.len() {
            return "";
        }
        let start = self.line_starts[line - 1] as usize;
        let end = self
            .line_starts
            .get(line)
            .map(|&e| e as usize)
            .unwrap_or(self.text.len());
        let text = &self.text[start..end];
        text.trim_end_matches('\n').trim_end_matches('\r')
    }

    pub fn line_count(&self) -> usize {
        self.line_starts.len()
    }

    pub fn slice(&self, span: Span) -> &str {
        let start = span.start as usize;
        let end = (span.end as usize).min(self.text.len());
        if start <= end && end <= self.text.len() {
            &self.text[start..end]
        } else {
            ""
        }
    }
}

/// The byte offset just past each non-ASCII character, with the running total,
/// through that character, of its UTF-8 bytes beyond its UTF-16 code units. Only
/// characters that end at or before an offset count toward its column, so the
/// excess subtracted never exceeds the bytes it covers.
fn compute_wide_chars(text: &str) -> Vec<(u32, u32)> {
    let mut excess = 0;
    text.char_indices()
        .filter(|(_, c)| !c.is_ascii())
        .map(|(offset, c)| {
            excess += (c.len_utf8() - c.len_utf16()) as u32;
            ((offset + c.len_utf8()) as u32, excess)
        })
        .collect()
}

const TAB_WIDTH: u32 = 8;

/// The byte offset just past each tab, with the column the tab advances to.
fn compute_tab_stops(text: &str) -> Vec<(u32, u32)> {
    let mut column = 0;
    text.char_indices()
        .filter_map(|(offset, c)| {
            column = match c {
                '\n' => 0,
                '\t' => (column / TAB_WIDTH + 1) * TAB_WIDTH,
                _ => column + c.len_utf16() as u32,
            };
            (c == '\t').then_some((offset as u32 + 1, column))
        })
        .collect()
}

fn compute_line_starts(text: &str) -> Vec<u32> {
    let mut starts = vec![0];
    for (i, c) in text.char_indices() {
        if c == '\n' {
            starts.push((i + 1) as u32);
        }
    }
    starts
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn line_col_single_line() {
        let src = Source::new("test.tla", "x = 42");
        assert_eq!(src.line_col(0), (1, 1));
        assert_eq!(src.line_col(2), (1, 3));
        assert_eq!(src.line_col(5), (1, 6));
    }

    #[test]
    fn line_col_multi_line() {
        let src = Source::new("test.tla", "line1\nline2\nline3");
        assert_eq!(src.line_col(0), (1, 1));
        assert_eq!(src.line_col(5), (1, 6));
        assert_eq!(src.line_col(6), (2, 1));
        assert_eq!(src.line_col(12), (3, 1));
    }

    #[test]
    fn line_text_retrieval() {
        let src = Source::new("test.tla", "first\nsecond\nthird");
        assert_eq!(src.line_text(1), "first");
        assert_eq!(src.line_text(2), "second");
        assert_eq!(src.line_text(3), "third");
    }

    #[test]
    fn slice_extraction() {
        let src = Source::new("test.tla", "hello world");
        assert_eq!(src.slice(Span::new(0, 5)), "hello");
        assert_eq!(src.slice(Span::new(6, 11)), "world");
    }

    #[test]
    fn layout_column_counts_utf16_code_units() {
        let text = "ab\n≜ x\né😀/\\\nplain";
        let src = Source::new("test.tla", text);
        let column = |needle: &str| src.layout_column(text.find(needle).unwrap() as u32);
        assert_eq!(column("b"), 1);
        assert_eq!(column("x"), 2);
        assert_eq!(column("/\\"), 3);
        assert_eq!(column("plain"), 0);
    }

    #[test]
    fn layout_column_inside_a_multibyte_character_does_not_underflow() {
        let src = Source::new("test.tla", "≜x");
        assert_eq!(src.layout_column(0), 0);
        assert_eq!(src.layout_column(1), 1);
        assert_eq!(src.layout_column(3), 1);
    }
    #[test]
    fn layout_column_advances_a_tab_to_the_next_multiple_of_eight() {
        let text = "\ta\n  \tb\tc\n12345678\td\n≜\t≜e\nf";
        let src = Source::new("test.tla", text);
        let column = |needle: &str| src.layout_column(text.find(needle).unwrap() as u32);
        let columns = ["a", "b", "c", "d", "e", "f"].map(column);
        assert_eq!(columns, [8, 8, 16, 16, 9, 0]);
        assert_eq!(src.layout_column(0), 0);
    }
}
