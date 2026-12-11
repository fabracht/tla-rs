use std::sync::Arc;

use crate::span::{Span, Spanned};

#[derive(Debug, Clone, PartialEq)]
pub enum Token {
    Ident(Arc<str>),
    Int(i64),
    Str(Arc<str>),
    True,
    False,

    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    LAngle,
    RAngle,
    Comma,
    Colon,
    Dot,
    Prime,
    Underscore,

    Eq,
    EqEq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
    Plus,
    Minus,
    Star,
    Div,
    Slash,
    Mod,
    DotDot,
    MapsTo,
    ColonGt,
    AtAt,
    At,
    Bang,

    And,
    Or,
    Not,
    Implies,
    Equiv,
    Eventually,
    Always,
    LeadsTo,
    In,
    NotIn,
    Union,
    BigUnion,
    Intersect,
    SetMinus,
    Subseteq,
    ProperSubset,
    Supseteq,
    ProperSupset,
    Times,

    Module,
    Extends,
    Variables,
    Constants,
    Assume,
    Theorem,
    Invariant,
    If,
    Then,
    Else,
    Case,
    Other,
    Let,
    Define,
    Def,
    Except,
    Domain,
    Subset,
    Cardinality,
    IsFiniteSet,
    Unchanged,
    Choose,
    Exists,
    Forall,
    Recursive,
    Lambda,
    Instance,
    Local,
    With,
    By,
    Prove,
    ProofDef,
    Qed,
    Lemma,
    Enabled,
    ProofStep,
    LabelSep,
    Semicolon,
    Dollar,
    Pipe,
    Caret,
    TransitiveClosure,
    ReflexiveTransitiveClosure,
    ActionCompose,
    Ampersand,
    LeftArrow,
    RightArrow,
    Concat,
    Len,
    Head,
    Tail,
    Append,
    SubSeq,
    SelectSeq,
    Seq,
    Print,
    Assert,
    JavaTime,
    SystemTime,
    Permutations,
    SortSeq,
    PrintT,
    TLCToString,
    RandomElement,
    TLCGet,
    TLCSet,
    Any,
    TLCEval,
    IsABag,
    BagToSet,
    SetToBag,
    BagIn,
    EmptyBag,
    BagUnion,
    SubBag,
    BagOfAll,
    BagCardinality,
    CopiesIn,
    BagAdd,
    BagSub,
    SqSubseteq,
    CustomOp(Arc<str>),

    Eof,
}

/// The built-in operators of the standard modules that the lexer reads as
/// keywords, with the number of arguments each takes.
const BUILTIN_OPERATORS: [(Token, &str, usize); 32] = [
    (Token::Cardinality, "Cardinality", 1),
    (Token::IsFiniteSet, "IsFiniteSet", 1),
    (Token::Len, "Len", 1),
    (Token::Head, "Head", 1),
    (Token::Tail, "Tail", 1),
    (Token::Append, "Append", 2),
    (Token::SubSeq, "SubSeq", 3),
    (Token::SelectSeq, "SelectSeq", 2),
    (Token::Seq, "Seq", 1),
    (Token::Print, "Print", 2),
    (Token::Assert, "Assert", 2),
    (Token::JavaTime, "JavaTime", 0),
    (Token::SystemTime, "SystemTime", 0),
    (Token::Permutations, "Permutations", 1),
    (Token::SortSeq, "SortSeq", 2),
    (Token::PrintT, "PrintT", 1),
    (Token::TLCToString, "ToString", 1),
    (Token::RandomElement, "RandomElement", 1),
    (Token::TLCGet, "TLCGet", 1),
    (Token::TLCSet, "TLCSet", 2),
    (Token::Any, "Any", 0),
    (Token::TLCEval, "TLCEval", 1),
    (Token::IsABag, "IsABag", 1),
    (Token::BagToSet, "BagToSet", 1),
    (Token::SetToBag, "SetToBag", 1),
    (Token::BagIn, "BagIn", 2),
    (Token::EmptyBag, "EmptyBag", 0),
    (Token::BagUnion, "BagUnion", 1),
    (Token::SubBag, "SubBag", 1),
    (Token::BagOfAll, "BagOfAll", 2),
    (Token::BagCardinality, "BagCardinality", 1),
    (Token::CopiesIn, "CopiesIn", 2),
];

/// The name and argument count of the built-in operator `token` reads as.
pub(crate) fn builtin_operator(token: &Token) -> Option<(&'static str, usize)> {
    BUILTIN_OPERATORS
        .iter()
        .find(|(builtin, _, _)| builtin == token)
        .map(|(_, name, arity)| (*name, *arity))
}

/// The argument count of the keyword built-in operator called `name`.
pub(crate) fn builtin_operator_arity(name: &str) -> Option<usize> {
    BUILTIN_OPERATORS
        .iter()
        .find(|(_, builtin, _)| *builtin == name)
        .map(|(_, _, arity)| *arity)
}

impl std::fmt::Display for Token {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Token::Ident(s) => write!(f, "identifier `{s}`"),
            Token::Int(n) => write!(f, "integer `{n}`"),
            Token::Str(s) => write!(f, "string \"{s}\""),
            Token::True => write!(f, "`TRUE`"),
            Token::False => write!(f, "`FALSE`"),
            Token::LParen => write!(f, "`(`"),
            Token::RParen => write!(f, "`)`"),
            Token::LBrace => write!(f, "`{{`"),
            Token::RBrace => write!(f, "`}}`"),
            Token::LBracket => write!(f, "`[`"),
            Token::RBracket => write!(f, "`]`"),
            Token::LAngle => write!(f, "`<<`"),
            Token::RAngle => write!(f, "`>>`"),
            Token::Comma => write!(f, "`,`"),
            Token::Colon => write!(f, "`:`"),
            Token::Dot => write!(f, "`.`"),
            Token::Prime => write!(f, "`'`"),
            Token::Underscore => write!(f, "`_`"),
            Token::Eq => write!(f, "`=`"),
            Token::EqEq => write!(f, "`==`"),
            Token::Neq => write!(f, "`#`"),
            Token::Lt => write!(f, "`<`"),
            Token::Le => write!(f, "`<=`"),
            Token::Gt => write!(f, "`>`"),
            Token::Ge => write!(f, "`>=`"),
            Token::Plus => write!(f, "`+`"),
            Token::Minus => write!(f, "`-`"),
            Token::Star => write!(f, "`*`"),
            Token::Div => write!(f, "`\\div`"),
            Token::Slash => write!(f, "`/`"),
            Token::Mod => write!(f, "`%`"),
            Token::DotDot => write!(f, "`..`"),
            Token::MapsTo => write!(f, "`|->`"),
            Token::ColonGt => write!(f, "`:>`"),
            Token::AtAt => write!(f, "`@@`"),
            Token::At => write!(f, "`@`"),
            Token::Bang => write!(f, "`!`"),
            Token::And => write!(f, "`/\\`"),
            Token::Or => write!(f, "`\\/`"),
            Token::Not => write!(f, "`~`"),
            Token::Implies => write!(f, "`=>`"),
            Token::Equiv => write!(f, "`<=>`"),
            Token::Eventually => write!(f, "`<>`"),
            Token::Always => write!(f, "`[]`"),
            Token::LeadsTo => write!(f, "`~>`"),
            Token::In => write!(f, "`\\in`"),
            Token::NotIn => write!(f, "`\\notin`"),
            Token::Union => write!(f, "`\\union`"),
            Token::BigUnion => write!(f, "`UNION`"),
            Token::Intersect => write!(f, "`\\intersect`"),
            Token::SetMinus => write!(f, "`\\`"),
            Token::Subseteq => write!(f, "`\\subseteq`"),
            Token::ProperSubset => write!(f, "`\\subset`"),
            Token::Supseteq => write!(f, "`\\supseteq`"),
            Token::ProperSupset => write!(f, "`\\supset`"),
            Token::Times => write!(f, "`\\X`"),
            Token::Module => write!(f, "`MODULE`"),
            Token::Extends => write!(f, "`EXTENDS`"),
            Token::Variables => write!(f, "`VARIABLES`"),
            Token::Constants => write!(f, "`CONSTANTS`"),
            Token::Assume => write!(f, "`ASSUME`"),
            Token::Theorem => write!(f, "`THEOREM`"),
            Token::Invariant => write!(f, "`INVARIANT`"),
            Token::If => write!(f, "`IF`"),
            Token::Then => write!(f, "`THEN`"),
            Token::Else => write!(f, "`ELSE`"),
            Token::Case => write!(f, "`CASE`"),
            Token::Other => write!(f, "`OTHER`"),
            Token::Let => write!(f, "`LET`"),
            Token::Define => write!(f, "`DEFINE`"),
            Token::Def => write!(f, "`IN`"),
            Token::Except => write!(f, "`EXCEPT`"),
            Token::Domain => write!(f, "`DOMAIN`"),
            Token::Subset => write!(f, "`SUBSET`"),
            Token::Cardinality => write!(f, "`Cardinality`"),
            Token::IsFiniteSet => write!(f, "`IsFiniteSet`"),
            Token::Unchanged => write!(f, "`UNCHANGED`"),
            Token::Choose => write!(f, "`CHOOSE`"),
            Token::Exists => write!(f, "`\\E`"),
            Token::Forall => write!(f, "`\\A`"),
            Token::Recursive => write!(f, "`RECURSIVE`"),
            Token::Lambda => write!(f, "`LAMBDA`"),
            Token::Instance => write!(f, "`INSTANCE`"),
            Token::Local => write!(f, "`LOCAL`"),
            Token::With => write!(f, "`WITH`"),
            Token::By => write!(f, "`BY`"),
            Token::Prove => write!(f, "`PROVE`"),
            Token::ProofDef => write!(f, "`PROOF`"),
            Token::Qed => write!(f, "`QED`"),
            Token::Lemma => write!(f, "`LEMMA`"),
            Token::Enabled => write!(f, "`ENABLED`"),
            Token::ProofStep => write!(f, "proof step"),
            Token::LabelSep => write!(f, "`::`"),
            Token::Semicolon => write!(f, "`;`"),
            Token::Dollar => write!(f, "`$`"),
            Token::Pipe => write!(f, "`|`"),
            Token::Caret => write!(f, "`^`"),
            Token::TransitiveClosure => write!(f, "`^+`"),
            Token::ReflexiveTransitiveClosure => write!(f, "`^*`"),
            Token::ActionCompose => write!(f, "`\\cdot`"),
            Token::Ampersand => write!(f, "`&`"),
            Token::LeftArrow => write!(f, "`<-`"),
            Token::RightArrow => write!(f, "`->`"),
            Token::Concat => write!(f, "`\\o`"),
            Token::Len => write!(f, "`Len`"),
            Token::Head => write!(f, "`Head`"),
            Token::Tail => write!(f, "`Tail`"),
            Token::Append => write!(f, "`Append`"),
            Token::SubSeq => write!(f, "`SubSeq`"),
            Token::SelectSeq => write!(f, "`SelectSeq`"),
            Token::Seq => write!(f, "`Seq`"),
            Token::Print => write!(f, "`Print`"),
            Token::Assert => write!(f, "`Assert`"),
            Token::JavaTime => write!(f, "`JavaTime`"),
            Token::SystemTime => write!(f, "`TLCSystemTime`"),
            Token::Permutations => write!(f, "`Permutations`"),
            Token::SortSeq => write!(f, "`SortSeq`"),
            Token::PrintT => write!(f, "`PrintT`"),
            Token::TLCToString => write!(f, "`ToString`"),
            Token::RandomElement => write!(f, "`RandomElement`"),
            Token::TLCGet => write!(f, "`TLCGet`"),
            Token::TLCSet => write!(f, "`TLCSet`"),
            Token::Any => write!(f, "`Any`"),
            Token::TLCEval => write!(f, "`TLCEval`"),
            Token::IsABag => write!(f, "`IsABag`"),
            Token::BagToSet => write!(f, "`BagToSet`"),
            Token::SetToBag => write!(f, "`SetToBag`"),
            Token::BagIn => write!(f, "`BagIn`"),
            Token::EmptyBag => write!(f, "`EmptyBag`"),
            Token::BagUnion => write!(f, "`BagUnion`"),
            Token::SubBag => write!(f, "`SubBag`"),
            Token::BagOfAll => write!(f, "`BagOfAll`"),
            Token::BagCardinality => write!(f, "`BagCardinality`"),
            Token::CopiesIn => write!(f, "`CopiesIn`"),
            Token::BagAdd => write!(f, "`(+)`"),
            Token::BagSub => write!(f, "`(-)`"),
            Token::SqSubseteq => write!(f, "`\\sqsubseteq`"),
            Token::CustomOp(name) => write!(f, "operator `{name}`"),
            Token::Eof => write!(f, "end of input"),
        }
    }
}

const BACKSLASH_OPERATORS: [&str; 58] = [
    "A",
    "AA",
    "E",
    "EE",
    "X",
    "approx",
    "asymp",
    "bigcirc",
    "bullet",
    "cap",
    "cdot",
    "circ",
    "cong",
    "cup",
    "div",
    "doteq",
    "equiv",
    "exists",
    "forall",
    "geq",
    "gg",
    "in",
    "intersect",
    "land",
    "leq",
    "ll",
    "lnot",
    "lor",
    "neg",
    "notin",
    "o",
    "odot",
    "ominus",
    "oplus",
    "oslash",
    "otimes",
    "prec",
    "preceq",
    "propto",
    "sim",
    "simeq",
    "sqcap",
    "sqcup",
    "sqsubset",
    "sqsubseteq",
    "sqsupset",
    "sqsupseteq",
    "star",
    "subset",
    "subseteq",
    "succ",
    "succeq",
    "supset",
    "supseteq",
    "times",
    "union",
    "uplus",
    "wr",
];

const UNICODE_OPERATORS: [(&str, &str); 35] = [
    ("≜", "=="),
    ("⇔", "<=>"),
    ("÷", "\\div"),
    ("⟨", "<<"),
    ("⟩", ">>"),
    ("↝", "~>"),
    ("←", "<-"),
    ("∘", "\\o"),
    ("⊙", "\\odot"),
    ("⊘", "\\oslash"),
    ("⊗", "\\otimes"),
    ("≺", "\\prec"),
    ("≻", "\\succ"),
    ("⊏", "\\sqsubset"),
    ("⊐", "\\sqsupset"),
    ("⊒", "\\sqsupseteq"),
    ("⊔", "\\sqcup"),
    ("⊓", "\\sqcap"),
    ("⊎", "\\uplus"),
    ("≀", "\\wr"),
    ("≪", "\\ll"),
    ("≫", "\\gg"),
    ("∼", "\\sim"),
    ("≃", "\\simeq"),
    ("≈", "\\approx"),
    ("≍", "\\asymp"),
    ("≅", "\\cong"),
    ("≐", "\\doteq"),
    ("∝", "\\propto"),
    ("⋆", "\\star"),
    ("◯", "\\bigcirc"),
    ("⪯", "\\preceq"),
    ("⪰", "\\succeq"),
    ("●", "\\bullet"),
    ("‥", ".."),
];

pub struct Lexer<'a> {
    input: &'a str,
    pos: usize,
    open_modules: usize,
    header_modules: usize,
    closed_modules: usize,
    module_ended: bool,
}

/// The offset of the first line that opens a module (`----` dashes, then
/// `MODULE`, after blanks): text before it is ignored, as SANY ignores it. 0 when
/// no line does, or when a module header appears after other text on an earlier
/// line, so a header that is not recognized is reported rather than skipped in
/// favour of a later, inner module.
fn module_header_offset(input: &str) -> usize {
    let mut offset = 0;
    for line in input.split_inclusive('\n') {
        let content = line.trim_start();
        if let Some(header) = module_header_start(content) {
            return match header {
                0 => offset + (line.len() - content.len()),
                _ => 0,
            };
        }
        offset += line.len();
    }
    0
}

/// The length of a module header's rest after its opening dashes,
/// ` MODULE Name ----`, so that what follows on the line (a comment, a `====`,
/// module text) is read as such; `None` when the rest is not in that form.
fn header_end(rest: &str) -> Option<usize> {
    let after_keyword = rest.trim_start().strip_prefix("MODULE")?;
    let name = after_keyword.trim_start();
    let after_name = name.trim_start_matches(|c: char| c.is_alphanumeric() || c == '_');
    if after_name.len() == name.len() {
        return None;
    }
    let dashes = after_name.trim_start();
    let after_dashes = dashes.trim_start_matches('-');
    (dashes.len() - after_dashes.len() >= 4).then(|| rest.len() - after_dashes.len())
}

/// Where the dash run of the first `MODULE` preceded by four or more dashes
/// begins in `line`; each dash run is scanned once.
fn module_header_start(line: &str) -> Option<usize> {
    line.match_indices("MODULE").find_map(|(at, _)| {
        let before = line[..at].trim_end();
        let dashes = before.len() - before.trim_end_matches('-').len();
        (dashes >= 4).then(|| before.len() - dashes)
    })
}

impl<'a> Lexer<'a> {
    pub fn new(input: &'a str) -> Self {
        Self {
            input,
            pos: module_header_offset(input),
            open_modules: 0,
            header_modules: 0,
            closed_modules: 0,
            module_ended: false,
        }
    }

    fn peek_char(&self) -> Option<char> {
        self.input[self.pos..].chars().next()
    }

    /// Whether the `_` at the current position begins an identifier rather than
    /// a standalone `_` token. A TLA+ identifier is a run of letters, digits and
    /// `_` containing at least one letter, so `__node` is an identifier while a
    /// lone `_` is not. The `_` is also standalone in the stuttering-subscript
    /// forms `[A]_v` and `<<A>>_v`, where it follows `]` or `>>` — there it is
    /// the subscript operator, not the head of the variable name.
    fn underscore_begins_ident(&self) -> bool {
        let before = &self.input[..self.pos];
        if before.ends_with(']') || before.ends_with(">>") || before.ends_with('⟩') {
            return false;
        }
        self.input[self.pos..]
            .chars()
            .take_while(|c| c.is_alphanumeric() || *c == '_')
            .any(char::is_alphabetic)
    }

    /// The rest of a string literal whose opening `"` was just consumed, through
    /// the closing `"`. As in SANY, `\"`, `\\`, `\n`, `\t`, `\r` and `\f` stand
    /// for one character each, and any other escape is an error, as is a string the
    /// line or the input ends inside.
    fn string_literal(&mut self) -> Result<Arc<str>, LexError> {
        let opening = self.pos - 1;
        let mut text = String::new();
        loop {
            let Some(c) = self.advance() else {
                return Err(LexError::new("unterminated string", opening));
            };
            match c {
                '"' => break,
                '\n' | '\r' => {
                    return Err(LexError::new(
                        "unterminated string: a line ends inside it",
                        opening,
                    ));
                }
                '\\' => {
                    let escape = self.pos - 1;
                    text.push(match self.advance() {
                        Some('"') => '"',
                        Some('\\') => '\\',
                        Some('n') => '\n',
                        Some('t') => '\t',
                        Some('r') => '\r',
                        Some('f') => '\u{c}',
                        other => {
                            let shown = other.map(String::from).unwrap_or_default();
                            return Err(LexError::new(
                                format!("unknown escape `\\{shown}` in a string"),
                                escape,
                            ));
                        }
                    });
                }
                c => text.push(c),
            }
        }
        Ok(text.into())
    }

    fn advance(&mut self) -> Option<char> {
        let c = self.peek_char()?;
        self.pos += c.len_utf8();
        Some(c)
    }

    fn skip_whitespace_and_comments(&mut self) -> Result<(), LexError> {
        loop {
            while self.peek_char().is_some_and(|c| c.is_whitespace()) {
                self.advance();
            }
            if self.starts_with("\\*") {
                while self.peek_char().is_some_and(|c| c != '\n') {
                    self.advance();
                }
            } else if self.starts_with("(*") {
                let opener = self.pos;
                self.advance();
                self.advance();
                let mut depth = 1;
                while depth > 0 && self.peek_char().is_some() {
                    if self.starts_with("(*") {
                        depth += 1;
                        self.advance();
                    } else if self.starts_with("*)") {
                        depth -= 1;
                        self.advance();
                    }
                    self.advance();
                }
                if depth > 0 {
                    return Err(LexError::new("unterminated comment", opener));
                }
            } else if self.starts_with("----") {
                let line_start = self.at_line_start();
                while self.peek_char() == Some('-') {
                    self.advance();
                }
                let module_line_end = line_start
                    .then(|| {
                        self.input[self.pos..]
                            .find('\n')
                            .map_or(self.input.len(), |end| self.pos + end)
                    })
                    .filter(|&line_end| {
                        self.input[self.pos..line_end].split_whitespace().next() == Some("MODULE")
                    });
                if let Some(line_end) = module_line_end {
                    self.open_modules += 1;
                    self.header_modules += 1;
                    self.pos = header_end(&self.input[self.pos..line_end])
                        .map_or(line_end, |end| self.pos + end);
                }
            } else if (self.at_line_start() && self.peek_char() == Some('='))
                || self.starts_with("====")
            {
                let start = self.pos;
                while self.peek_char() == Some('=') {
                    self.advance();
                }
                if self.pos - start >= 4 {
                    if self.open_modules > 0 {
                        self.open_modules -= 1;
                        self.closed_modules += 1;
                        if self.open_modules == 0 {
                            self.module_ended = true;
                            return Ok(());
                        }
                    }
                    while self.peek_char().is_some_and(|c| c != '\n') {
                        self.advance();
                    }
                } else {
                    self.pos = start;
                    break;
                }
            } else {
                break;
            }
        }
        Ok(())
    }

    fn at_line_start(&self) -> bool {
        self.input[..self.pos]
            .bytes()
            .rev()
            .find(|b| !matches!(b, b' ' | b'\t' | b'\r'))
            .is_none_or(|b| b == b'\n')
    }

    fn starts_with(&self, s: &str) -> bool {
        self.input[self.pos..].starts_with(s)
    }

    fn unicode_operator(&mut self) -> Option<Token> {
        if self.input.as_bytes().get(self.pos).is_none_or(u8::is_ascii) {
            return None;
        }
        let (symbol, ascii) = UNICODE_OPERATORS
            .iter()
            .find(|(symbol, _)| self.starts_with(symbol))?;
        let token = Lexer::new(ascii).next_token_inner().ok()?;
        self.pos += symbol.len();
        Some(token)
    }

    fn backslash_operator(&mut self) -> Option<Token> {
        let rest = self.input[self.pos..].strip_prefix('\\')?;
        let name = BACKSLASH_OPERATORS
            .iter()
            .filter(|name| rest.starts_with(**name))
            .max_by_key(|name| name.len())?;
        self.pos += 1 + name.len();
        Some(match *name {
            "leq" => Token::Le,
            "geq" => Token::Ge,
            "land" => Token::And,
            "lor" => Token::Or,
            "notin" => Token::NotIn,
            "in" => Token::In,
            "union" | "cup" => Token::Union,
            "intersect" | "cap" => Token::Intersect,
            "subseteq" => Token::Subseteq,
            "subset" => Token::ProperSubset,
            "supseteq" => Token::Supseteq,
            "supset" => Token::ProperSupset,
            "times" | "X" => Token::Times,
            "oplus" => Token::BagAdd,
            "ominus" => Token::BagSub,
            "sqsubseteq" => Token::SqSubseteq,
            "div" => Token::Div,
            "cdot" => Token::ActionCompose,
            "E" | "exists" => Token::Exists,
            "A" | "forall" => Token::Forall,
            "lnot" | "neg" => Token::Not,
            "equiv" => Token::Equiv,
            "o" => Token::Concat,
            other => Token::CustomOp(other.into()),
        })
    }

    fn consume(&mut self, s: &str) -> bool {
        if self.starts_with(s) {
            self.pos += s.len();
            true
        } else {
            false
        }
    }

    pub fn next_token(&mut self) -> Result<Token, String> {
        self.skip_whitespace_and_comments()
            .map_err(|error| error.message)?;

        if self.module_ended {
            return Ok(Token::Eof);
        }
        if self.pos >= self.input.len() {
            return match self.unclosed_module() {
                Some(error) => Err(error.message),
                None => Ok(Token::Eof),
            };
        }

        if let Some(token) = self.unicode_operator() {
            return Ok(token);
        }

        if self.consume("<=>") || self.consume("≡") {
            return Ok(Token::Equiv);
        }
        if self.consume("<>") || self.consume("◇") {
            return Ok(Token::Eventually);
        }
        if self.consume("[]") || self.consume("□") {
            return Ok(Token::Always);
        }
        if self.consume("~>") {
            return Ok(Token::LeadsTo);
        }
        if self.starts_with("<") {
            // A proof-step token is `<level>` with a *mandatory* closing `>`
            // (e.g. `<3>`, `<3>2.`). Without the `>` this is the less-than
            // operator applied to a number — `x<5` means `x < 5`, not a proof
            // step — so require the `>` before committing.
            let after = &self.input[self.pos + 1..];
            let after_digits = after.trim_start_matches(|c: char| c.is_ascii_digit());
            if after_digits.len() < after.len() && after_digits.starts_with('>') {
                self.advance();
                while self.peek_char().is_some_and(|c| c.is_ascii_digit()) {
                    self.advance();
                }
                self.advance();
                while self
                    .peek_char()
                    .is_some_and(|c| c.is_alphanumeric() || c == '.')
                {
                    self.advance();
                }
                return Ok(Token::ProofStep);
            }
        }
        if self.consume("<<") {
            return Ok(Token::LAngle);
        }
        if self.consume(">>") {
            return Ok(Token::RAngle);
        }
        if self.consume("..") {
            return Ok(Token::DotDot);
        }
        if self.consume("|->") || self.consume("↦") {
            return Ok(Token::MapsTo);
        }
        if self.consume("::") {
            return Ok(Token::LabelSep);
        }
        if self.consume(":>") {
            return Ok(Token::ColonGt);
        }
        if self.consume("@@") {
            return Ok(Token::AtAt);
        }
        if self.consume("@") {
            return Ok(Token::At);
        }
        if self.consume("==") {
            return Ok(Token::EqEq);
        }
        if self.consume("#") || self.consume("/=") || self.consume("\\#") || self.consume("≠") {
            return Ok(Token::Neq);
        }
        if self.consume("<=") || self.consume("=<") || self.consume("≤") {
            return Ok(Token::Le);
        }
        if self.consume(">=") || self.consume("≥") {
            return Ok(Token::Ge);
        }
        if self.consume("/\\") || self.consume("∧") {
            return Ok(Token::And);
        }
        if self.consume("\\/") || self.consume("∨") {
            return Ok(Token::Or);
        }
        if self.consume("=>") || self.consume("⟹") || self.consume("⇒") {
            return Ok(Token::Implies);
        }
        if self.consume("∉") {
            return Ok(Token::NotIn);
        }
        if self.consume("∈") {
            return Ok(Token::In);
        }
        if self.consume("∪") {
            return Ok(Token::Union);
        }
        if self.consume("∩") {
            return Ok(Token::Intersect);
        }
        if self.consume("⊆") {
            return Ok(Token::Subseteq);
        }
        if self.consume("⊂") {
            return Ok(Token::ProperSubset);
        }
        if self.consume("⊇") {
            return Ok(Token::Supseteq);
        }
        if self.consume("⊃") {
            return Ok(Token::ProperSupset);
        }
        if self.consume("×") {
            return Ok(Token::Times);
        }
        if self.consume("(+)") || self.consume("⊕") {
            return Ok(Token::BagAdd);
        }
        if self.consume("(-)") || self.consume("⊖") {
            return Ok(Token::BagSub);
        }
        if self.consume("⊑") {
            return Ok(Token::SqSubseteq);
        }
        if self.consume("⋅") {
            return Ok(Token::ActionCompose);
        }
        if self.starts_with("\\b") {
            let rest = &self.input[self.pos + 2..];
            if let Some(c) = rest.chars().next()
                && (c == '0' || c == '1')
            {
                self.pos += 2;
                let start = self.pos;
                while self.peek_char().is_some_and(|c| c == '0' || c == '1') {
                    self.advance();
                }
                let n = i64::from_str_radix(&self.input[start..self.pos], 2)
                    .map_err(|_| "invalid binary integer")?;
                return Ok(Token::Int(n));
            }
        }
        if self.starts_with("\\o") {
            let rest = &self.input[self.pos + 2..];
            if let Some(c) = rest.chars().next()
                && c.is_ascii_digit()
                && c < '8'
            {
                self.pos += 2;
                let start = self.pos;
                while self
                    .peek_char()
                    .is_some_and(|c| c.is_ascii_digit() && c < '8')
                {
                    self.advance();
                }
                let n = i64::from_str_radix(&self.input[start..self.pos], 8)
                    .map_err(|_| "invalid octal integer")?;
                return Ok(Token::Int(n));
            }
        }
        if self.starts_with("\\h") || self.starts_with("\\H") {
            let rest = &self.input[self.pos + 2..];
            if let Some(c) = rest.chars().next()
                && c.is_ascii_hexdigit()
            {
                self.pos += 2;
                let start = self.pos;
                while self.peek_char().is_some_and(|c| c.is_ascii_hexdigit()) {
                    self.advance();
                }
                let n = i64::from_str_radix(&self.input[start..self.pos], 16)
                    .map_err(|_| "invalid hexadecimal integer")?;
                return Ok(Token::Int(n));
            }
        }
        if self.consume("∃") {
            return Ok(Token::Exists);
        }
        if self.consume("∀") {
            return Ok(Token::Forall);
        }
        if self.consume("~") || self.consume("¬") {
            return Ok(Token::Not);
        }
        if let Some(token) = self.backslash_operator() {
            return Ok(token);
        }
        if self.consume("\\") {
            return Ok(Token::SetMinus);
        }
        if self.consume("<-") {
            return Ok(Token::LeftArrow);
        }
        if self.consume("->") || self.consume("→") {
            return Ok(Token::RightArrow);
        }

        let c = match self.peek_char() {
            Some(c) => c,
            None => return Err("unexpected end of input".to_string()),
        };

        if c == '(' {
            self.advance();
            return Ok(Token::LParen);
        }
        if c == ')' {
            self.advance();
            return Ok(Token::RParen);
        }
        if c == '{' {
            self.advance();
            return Ok(Token::LBrace);
        }
        if c == '}' {
            self.advance();
            return Ok(Token::RBrace);
        }
        if c == '[' {
            self.advance();
            return Ok(Token::LBracket);
        }
        if c == ']' {
            self.advance();
            return Ok(Token::RBracket);
        }
        if c == ',' {
            self.advance();
            return Ok(Token::Comma);
        }
        if c == ':' {
            self.advance();
            return Ok(Token::Colon);
        }
        if c == '.' {
            self.advance();
            return Ok(Token::Dot);
        }
        if c == '\'' {
            self.advance();
            return Ok(Token::Prime);
        }
        if c == '_' && !self.underscore_begins_ident() {
            self.advance();
            return Ok(Token::Underscore);
        }
        if c == ';' {
            self.advance();
            return Ok(Token::Semicolon);
        }
        if c == '$' {
            self.advance();
            return Ok(Token::Dollar);
        }
        if c == '|' {
            self.advance();
            return Ok(Token::Pipe);
        }
        if self.consume("^+") || self.consume("⁺") {
            return Ok(Token::TransitiveClosure);
        }
        if self.consume("^*") {
            return Ok(Token::ReflexiveTransitiveClosure);
        }
        if c == '^' {
            self.advance();
            return Ok(Token::Caret);
        }
        if c == '&' {
            self.advance();
            return Ok(Token::Ampersand);
        }
        if c == '=' {
            self.advance();
            return Ok(Token::Eq);
        }
        if c == '<' {
            self.advance();
            return Ok(Token::Lt);
        }
        if c == '>' {
            self.advance();
            return Ok(Token::Gt);
        }
        if c == '+' {
            self.advance();
            return Ok(Token::Plus);
        }
        if c == '-' {
            self.advance();
            return Ok(Token::Minus);
        }
        if c == '*' {
            self.advance();
            return Ok(Token::Star);
        }
        if c == '%' {
            self.advance();
            return Ok(Token::Mod);
        }
        if c == '/' {
            self.advance();
            return Ok(Token::Slash);
        }
        if c == '!' {
            self.advance();
            return Ok(Token::Bang);
        }

        if c == '"' {
            self.advance();
            return Ok(Token::Str(self.string_literal()?));
        }

        if c.is_ascii_digit() {
            let start = self.pos;
            while self.peek_char().is_some_and(|c| c.is_ascii_digit()) {
                self.advance();
            }
            let n: i64 = self.input[start..self.pos]
                .parse()
                .map_err(|_| "invalid integer")?;
            return Ok(Token::Int(n));
        }

        if c.is_alphabetic() || c == '_' {
            let start = self.pos;
            while self
                .peek_char()
                .is_some_and(|c| c.is_alphanumeric() || c == '_')
            {
                self.advance();
            }
            let ident = &self.input[start..self.pos];
            let tok = match ident {
                "TRUE" => Token::True,
                "FALSE" => Token::False,
                "MODULE" => {
                    self.open_modules += 1;
                    Token::Module
                }
                "EXTENDS" => Token::Extends,
                "VARIABLES" | "VARIABLE" => Token::Variables,
                "CONSTANTS" | "CONSTANT" => Token::Constants,
                "ASSUME" | "ASSUMPTION" | "AXIOM" => Token::Assume,
                "THEOREM" => Token::Theorem,
                "Invariant" => Token::Invariant,
                "IF" => Token::If,
                "THEN" => Token::Then,
                "ELSE" => Token::Else,
                "CASE" => Token::Case,
                "OTHER" => Token::Other,
                "LET" => Token::Let,
                "IN" => Token::Def,
                "EXCEPT" => Token::Except,
                "DOMAIN" => Token::Domain,
                "SUBSET" => Token::Subset,
                "UNION" => Token::BigUnion,
                "Cardinality" => Token::Cardinality,
                "IsFiniteSet" => Token::IsFiniteSet,
                "UNCHANGED" => Token::Unchanged,
                "CHOOSE" => Token::Choose,
                "RECURSIVE" => Token::Recursive,
                "LAMBDA" => Token::Lambda,
                "INSTANCE" => Token::Instance,
                "LOCAL" => Token::Local,
                "WITH" => Token::With,
                "Len" => Token::Len,
                "Head" => Token::Head,
                "Tail" => Token::Tail,
                "Append" => Token::Append,
                "SubSeq" => Token::SubSeq,
                "SelectSeq" => Token::SelectSeq,
                "Seq" => Token::Seq,
                "Print" => Token::Print,
                "Assert" => Token::Assert,
                "JavaTime" => Token::JavaTime,
                "SystemTime" => Token::SystemTime,
                "Permutations" => Token::Permutations,
                "SortSeq" => Token::SortSeq,
                "PrintT" => Token::PrintT,
                "ToString" => Token::TLCToString,
                "RandomElement" => Token::RandomElement,
                "TLCGet" => Token::TLCGet,
                "TLCSet" => Token::TLCSet,
                "Any" => Token::Any,
                "TLCEval" => Token::TLCEval,
                "IsABag" => Token::IsABag,
                "BagToSet" => Token::BagToSet,
                "SetToBag" => Token::SetToBag,
                "BagIn" => Token::BagIn,
                "EmptyBag" => Token::EmptyBag,
                "BagUnion" => Token::BagUnion,
                "SubBag" => Token::SubBag,
                "BagOfAll" => Token::BagOfAll,
                "BagCardinality" => Token::BagCardinality,
                "CopiesIn" => Token::CopiesIn,
                "BY" => Token::By,
                "DEF" => Token::ProofDef,
                "QED" => Token::Qed,
                "LEMMA" => Token::Lemma,
                "ENABLED" => Token::Enabled,
                "DEFINE" => Token::Define,
                "PICK" => Token::Choose,
                "WITNESS" => Token::By,
                "OBVIOUS" => Token::By,
                "OMITTED" => Token::By,
                "NEW" => Token::By,
                "PROVE" => Token::Prove,
                "SUFFICES" => Token::By,
                "COROLLARY" => Token::Lemma,
                "HAVE" => Token::By,
                "TAKE" => Token::By,
                "USE" => Token::By,
                "HIDE" => Token::By,
                "DEFS" => Token::ProofDef,
                "ONLY" => Token::By,
                _ => Token::Ident(crate::intern::intern(ident)),
            };
            return Ok(tok);
        }

        Err(format!("unexpected character: {}", c))
    }

    pub fn tokenize(&mut self) -> Result<Vec<Token>, String> {
        let mut tokens = Vec::new();
        loop {
            let tok = self.next_token()?;
            if tok == Token::Eof {
                tokens.push(tok);
                break;
            }
            tokens.push(tok);
        }
        Ok(tokens)
    }

    /// The error for an input that ended inside a module, before its `====` line,
    /// as SANY reports it: a truncated file is not checked as if it were whole.
    /// Only modules opened by a `---- MODULE` line count, so a stray `MODULE`
    /// keyword is left to the parser to report. The error points at the start of
    /// the last character, so its span stays inside the input. The spanned token
    /// stream ends normally and the parser reports this after the module's own
    /// errors, as SANY reports the first error in the file.
    pub fn unclosed_module(&self) -> Option<LexError> {
        (self.header_modules > self.closed_modules).then(|| {
            LexError::new(
                "the module is not closed: expected a ==== line before the end of the file",
                self.input
                    .char_indices()
                    .next_back()
                    .map_or(0, |(at, _)| at),
            )
        })
    }

    pub fn next_token_spanned(&mut self) -> Result<Spanned<Token>, LexError> {
        self.skip_whitespace_and_comments()?;

        let start = self.pos as u32;

        if self.module_ended {
            return Ok(Spanned::new(Token::Eof, Span::new(start, start)));
        }
        if self.pos >= self.input.len() {
            return Ok(Spanned::new(Token::Eof, Span::new(start, start)));
        }

        let token = self.next_token_inner()?;
        let end = self.pos as u32;

        Ok(Spanned::new(token, Span::new(start, end)))
    }

    fn next_token_inner(&mut self) -> Result<Token, LexError> {
        if let Some(token) = self.unicode_operator() {
            return Ok(token);
        }
        if self.consume("<=>") || self.consume("≡") {
            return Ok(Token::Equiv);
        }
        if self.consume("<>") || self.consume("◇") {
            return Ok(Token::Eventually);
        }
        if self.consume("[]") || self.consume("□") {
            return Ok(Token::Always);
        }
        if self.consume("~>") {
            return Ok(Token::LeadsTo);
        }
        if self.starts_with("<") {
            // A proof-step token is `<level>` with a *mandatory* closing `>`
            // (e.g. `<3>`, `<3>2.`). Without the `>` this is the less-than
            // operator applied to a number — `x<5` means `x < 5`, not a proof
            // step — so require the `>` before committing.
            let after = &self.input[self.pos + 1..];
            let after_digits = after.trim_start_matches(|c: char| c.is_ascii_digit());
            if after_digits.len() < after.len() && after_digits.starts_with('>') {
                self.advance();
                while self.peek_char().is_some_and(|c| c.is_ascii_digit()) {
                    self.advance();
                }
                self.advance();
                while self
                    .peek_char()
                    .is_some_and(|c| c.is_alphanumeric() || c == '.')
                {
                    self.advance();
                }
                return Ok(Token::ProofStep);
            }
        }
        if self.consume("<<") {
            return Ok(Token::LAngle);
        }
        if self.consume(">>") {
            return Ok(Token::RAngle);
        }
        if self.consume("..") {
            return Ok(Token::DotDot);
        }
        if self.consume("|->") || self.consume("↦") {
            return Ok(Token::MapsTo);
        }
        if self.consume("::") {
            return Ok(Token::LabelSep);
        }
        if self.consume(":>") {
            return Ok(Token::ColonGt);
        }
        if self.consume("@@") {
            return Ok(Token::AtAt);
        }
        if self.consume("@") {
            return Ok(Token::At);
        }
        if self.consume("==") {
            return Ok(Token::EqEq);
        }
        if self.consume("#") || self.consume("/=") || self.consume("\\#") || self.consume("≠") {
            return Ok(Token::Neq);
        }
        if self.consume("<=") || self.consume("=<") || self.consume("≤") {
            return Ok(Token::Le);
        }
        if self.consume(">=") || self.consume("≥") {
            return Ok(Token::Ge);
        }
        if self.consume("/\\") || self.consume("∧") {
            return Ok(Token::And);
        }
        if self.consume("\\/") || self.consume("∨") {
            return Ok(Token::Or);
        }
        if self.consume("=>") || self.consume("⟹") || self.consume("⇒") {
            return Ok(Token::Implies);
        }
        if self.consume("∉") {
            return Ok(Token::NotIn);
        }
        if self.consume("∈") {
            return Ok(Token::In);
        }
        if self.consume("∪") {
            return Ok(Token::Union);
        }
        if self.consume("∩") {
            return Ok(Token::Intersect);
        }
        if self.consume("⊆") {
            return Ok(Token::Subseteq);
        }
        if self.consume("⊂") {
            return Ok(Token::ProperSubset);
        }
        if self.consume("⊇") {
            return Ok(Token::Supseteq);
        }
        if self.consume("⊃") {
            return Ok(Token::ProperSupset);
        }
        if self.consume("×") {
            return Ok(Token::Times);
        }
        if self.consume("(+)") || self.consume("⊕") {
            return Ok(Token::BagAdd);
        }
        if self.consume("(-)") || self.consume("⊖") {
            return Ok(Token::BagSub);
        }
        if self.consume("⊑") {
            return Ok(Token::SqSubseteq);
        }
        if self.consume("⋅") {
            return Ok(Token::ActionCompose);
        }
        if self.starts_with("\\b") {
            let rest = &self.input[self.pos + 2..];
            if let Some(c) = rest.chars().next()
                && (c == '0' || c == '1')
            {
                self.pos += 2;
                let start = self.pos;
                while self.peek_char().is_some_and(|c| c == '0' || c == '1') {
                    self.advance();
                }
                let n = i64::from_str_radix(&self.input[start..self.pos], 2)
                    .map_err(|_| LexError::new("invalid binary integer", self.pos))?;
                return Ok(Token::Int(n));
            }
        }
        if self.starts_with("\\o") {
            let rest = &self.input[self.pos + 2..];
            if let Some(c) = rest.chars().next()
                && c.is_ascii_digit()
                && c < '8'
            {
                self.pos += 2;
                let start = self.pos;
                while self
                    .peek_char()
                    .is_some_and(|c| c.is_ascii_digit() && c < '8')
                {
                    self.advance();
                }
                let n = i64::from_str_radix(&self.input[start..self.pos], 8)
                    .map_err(|_| LexError::new("invalid octal integer", self.pos))?;
                return Ok(Token::Int(n));
            }
        }
        if self.starts_with("\\h") || self.starts_with("\\H") {
            let rest = &self.input[self.pos + 2..];
            if let Some(c) = rest.chars().next()
                && c.is_ascii_hexdigit()
            {
                self.pos += 2;
                let start = self.pos;
                while self.peek_char().is_some_and(|c| c.is_ascii_hexdigit()) {
                    self.advance();
                }
                let n = i64::from_str_radix(&self.input[start..self.pos], 16)
                    .map_err(|_| LexError::new("invalid hexadecimal integer", self.pos))?;
                return Ok(Token::Int(n));
            }
        }
        if self.consume("∃") {
            return Ok(Token::Exists);
        }
        if self.consume("∀") {
            return Ok(Token::Forall);
        }
        if self.consume("~") || self.consume("¬") {
            return Ok(Token::Not);
        }
        if let Some(token) = self.backslash_operator() {
            return Ok(token);
        }
        if self.consume("\\") {
            return Ok(Token::SetMinus);
        }
        if self.consume("<-") {
            return Ok(Token::LeftArrow);
        }
        if self.consume("->") || self.consume("→") {
            return Ok(Token::RightArrow);
        }

        let c = self
            .peek_char()
            .ok_or_else(|| LexError::new("unexpected end of input", self.pos))?;

        if c == '(' {
            self.advance();
            return Ok(Token::LParen);
        }
        if c == ')' {
            self.advance();
            return Ok(Token::RParen);
        }
        if c == '{' {
            self.advance();
            return Ok(Token::LBrace);
        }
        if c == '}' {
            self.advance();
            return Ok(Token::RBrace);
        }
        if c == '[' {
            self.advance();
            return Ok(Token::LBracket);
        }
        if c == ']' {
            self.advance();
            return Ok(Token::RBracket);
        }
        if c == ',' {
            self.advance();
            return Ok(Token::Comma);
        }
        if c == ':' {
            self.advance();
            return Ok(Token::Colon);
        }
        if c == '.' {
            self.advance();
            return Ok(Token::Dot);
        }
        if c == '\'' {
            self.advance();
            return Ok(Token::Prime);
        }
        if c == '_' && !self.underscore_begins_ident() {
            self.advance();
            return Ok(Token::Underscore);
        }
        if c == ';' {
            self.advance();
            return Ok(Token::Semicolon);
        }
        if c == '$' {
            self.advance();
            return Ok(Token::Dollar);
        }
        if c == '|' {
            self.advance();
            return Ok(Token::Pipe);
        }
        if self.consume("^+") || self.consume("⁺") {
            return Ok(Token::TransitiveClosure);
        }
        if self.consume("^*") {
            return Ok(Token::ReflexiveTransitiveClosure);
        }
        if c == '^' {
            self.advance();
            return Ok(Token::Caret);
        }
        if c == '&' {
            self.advance();
            return Ok(Token::Ampersand);
        }
        if c == '=' {
            self.advance();
            return Ok(Token::Eq);
        }
        if c == '<' {
            self.advance();
            return Ok(Token::Lt);
        }
        if c == '>' {
            self.advance();
            return Ok(Token::Gt);
        }
        if c == '+' {
            self.advance();
            return Ok(Token::Plus);
        }
        if c == '-' {
            self.advance();
            return Ok(Token::Minus);
        }
        if c == '*' {
            self.advance();
            return Ok(Token::Star);
        }
        if c == '%' {
            self.advance();
            return Ok(Token::Mod);
        }
        if c == '/' {
            self.advance();
            return Ok(Token::Slash);
        }
        if c == '!' {
            self.advance();
            return Ok(Token::Bang);
        }

        if c == '"' {
            self.advance();
            return Ok(Token::Str(self.string_literal()?));
        }

        if c.is_ascii_digit() {
            let start = self.pos;
            while self.peek_char().is_some_and(|c| c.is_ascii_digit()) {
                self.advance();
            }
            let n: i64 = self.input[start..self.pos]
                .parse()
                .map_err(|_| LexError::new("invalid integer", start))?;
            return Ok(Token::Int(n));
        }

        if c.is_alphabetic() || c == '_' {
            let start = self.pos;
            while self
                .peek_char()
                .is_some_and(|c| c.is_alphanumeric() || c == '_')
            {
                self.advance();
            }
            let ident = &self.input[start..self.pos];
            let tok = match ident {
                "TRUE" => Token::True,
                "FALSE" => Token::False,
                "MODULE" => {
                    self.open_modules += 1;
                    Token::Module
                }
                "EXTENDS" => Token::Extends,
                "VARIABLES" | "VARIABLE" => Token::Variables,
                "CONSTANTS" | "CONSTANT" => Token::Constants,
                "ASSUME" | "ASSUMPTION" | "AXIOM" => Token::Assume,
                "THEOREM" => Token::Theorem,
                "Invariant" => Token::Invariant,
                "IF" => Token::If,
                "THEN" => Token::Then,
                "ELSE" => Token::Else,
                "CASE" => Token::Case,
                "OTHER" => Token::Other,
                "LET" => Token::Let,
                "IN" => Token::Def,
                "EXCEPT" => Token::Except,
                "DOMAIN" => Token::Domain,
                "SUBSET" => Token::Subset,
                "UNION" => Token::BigUnion,
                "Cardinality" => Token::Cardinality,
                "IsFiniteSet" => Token::IsFiniteSet,
                "UNCHANGED" => Token::Unchanged,
                "CHOOSE" => Token::Choose,
                "RECURSIVE" => Token::Recursive,
                "LAMBDA" => Token::Lambda,
                "INSTANCE" => Token::Instance,
                "LOCAL" => Token::Local,
                "WITH" => Token::With,
                "Len" => Token::Len,
                "Head" => Token::Head,
                "Tail" => Token::Tail,
                "Append" => Token::Append,
                "SubSeq" => Token::SubSeq,
                "SelectSeq" => Token::SelectSeq,
                "Seq" => Token::Seq,
                "Print" => Token::Print,
                "Assert" => Token::Assert,
                "JavaTime" => Token::JavaTime,
                "SystemTime" => Token::SystemTime,
                "Permutations" => Token::Permutations,
                "SortSeq" => Token::SortSeq,
                "PrintT" => Token::PrintT,
                "ToString" => Token::TLCToString,
                "RandomElement" => Token::RandomElement,
                "TLCGet" => Token::TLCGet,
                "TLCSet" => Token::TLCSet,
                "Any" => Token::Any,
                "TLCEval" => Token::TLCEval,
                "IsABag" => Token::IsABag,
                "BagToSet" => Token::BagToSet,
                "SetToBag" => Token::SetToBag,
                "BagIn" => Token::BagIn,
                "EmptyBag" => Token::EmptyBag,
                "BagUnion" => Token::BagUnion,
                "SubBag" => Token::SubBag,
                "BagOfAll" => Token::BagOfAll,
                "BagCardinality" => Token::BagCardinality,
                "CopiesIn" => Token::CopiesIn,
                "BY" => Token::By,
                "DEF" => Token::ProofDef,
                "QED" => Token::Qed,
                "LEMMA" => Token::Lemma,
                "ENABLED" => Token::Enabled,
                "DEFINE" => Token::Define,
                "PICK" => Token::Choose,
                "WITNESS" => Token::By,
                "OBVIOUS" => Token::By,
                "OMITTED" => Token::By,
                "NEW" => Token::By,
                "PROVE" => Token::Prove,
                "SUFFICES" => Token::By,
                "COROLLARY" => Token::Lemma,
                "HAVE" => Token::By,
                "TAKE" => Token::By,
                "USE" => Token::By,
                "HIDE" => Token::By,
                "DEFS" => Token::ProofDef,
                "ONLY" => Token::By,
                _ => Token::Ident(crate::intern::intern(ident)),
            };
            return Ok(tok);
        }

        Err(LexError::new(
            format!("unexpected character: {}", c),
            self.pos,
        ))
    }

    pub fn tokenize_spanned(&mut self) -> Result<Vec<Spanned<Token>>, LexError> {
        let mut tokens = Vec::new();
        loop {
            let tok = self.next_token_spanned()?;
            let is_eof = tok.value == Token::Eof;
            tokens.push(tok);
            if is_eof {
                break;
            }
        }
        Ok(tokens)
    }
}

#[derive(Debug, Clone)]
pub struct LexError {
    pub message: String,
    pub offset: usize,
}

impl LexError {
    pub fn new(message: impl Into<String>, offset: usize) -> Self {
        Self {
            message: message.into(),
            offset,
        }
    }

    pub fn span(&self) -> Span {
        Span::new(self.offset as u32, (self.offset + 1) as u32)
    }
}

impl std::fmt::Display for LexError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.message)
    }
}

impl From<LexError> for String {
    fn from(e: LexError) -> String {
        e.message
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn string_escapes_stand_for_one_character_each() {
        let mut lexer = Lexer::new(r#""a\"b\\c\nd\te\rf\fg""#);
        assert_eq!(
            lexer.tokenize().unwrap(),
            vec![Token::Str("a\"b\\c\nd\te\rf\u{c}g".into()), Token::Eof]
        );
    }

    #[test]
    fn an_unterminated_string_is_an_error() {
        for input in ["\"abc", "\"abc\ndef\""] {
            let error = Lexer::new(input).tokenize().unwrap_err();
            assert!(error.contains("unterminated string"), "{input:?}: {error}");
        }
    }

    #[test]
    fn a_byte_order_mark_before_the_header_is_not_skipped_for_an_inner_module() {
        let input = "\u{feff}---- MODULE M ----\n---- MODULE Inner ----\n====\n====\n";
        assert_eq!(module_header_offset(input), 0);
    }

    #[test]
    fn a_long_dash_run_in_the_preamble_is_scanned_in_linear_time() {
        let input = format!("{}\n---- MODULE M ----\n====\n", "-".repeat(400_000));
        let started = std::time::Instant::now();
        assert_eq!(module_header_offset(&input), 400_001);
        assert!(started.elapsed().as_secs() < 2, "{:?}", started.elapsed());
    }

    #[test]
    fn an_unrecognized_header_is_not_skipped_for_an_inner_module() {
        let input = "junk ---- MODULE M ----\n---- MODULE Inner ----\n====\n====\n";
        assert_eq!(module_header_offset(input), 0);
    }

    #[test]
    fn a_module_without_its_closing_line_is_an_error() {
        let error = Lexer::new("---- MODULE M ----\nx == 1\n")
            .tokenize()
            .unwrap_err();
        assert!(error.contains("the module is not closed"), "{error}");
        assert!(Lexer::new("x + 1").tokenize().is_ok());
        assert!(Lexer::new("x' = MODULE").tokenize().is_ok());
        let mut unclosed = Lexer::new("---- MODULE M ----\nx == 1\n");
        assert!(unclosed.tokenize_spanned().is_ok());
        assert_eq!(
            unclosed.unclosed_module().map(|error| error.offset),
            Some(25)
        );
        let mut multibyte = Lexer::new("---- MODULE M ----\n\\* café");
        assert!(multibyte.tokenize_spanned().is_ok());
        assert_eq!(
            multibyte.unclosed_module().map(|error| error.offset),
            Some("---- MODULE M ----\n\\* caf".len())
        );
        assert!(
            Lexer::new("---- MODULE M ----\nx == 1 ====\n")
                .tokenize()
                .is_ok()
        );
        assert!(
            Lexer::new("---- MODULE M ----\nx == 1\n====\n")
                .tokenize()
                .is_ok()
        );
        assert!(Lexer::new("---- MODULE M ---- ====\n").tokenize().is_ok());
        assert!(
            Lexer::new("---- MODULE M ---- \\* ====\nx == 1\n")
                .tokenize()
                .is_err()
        );
        assert!(
            Lexer::new("---- MODULE M ---- (* a\n==== *)\nx == 1\n====\n")
                .tokenize()
                .is_ok()
        );
        assert_eq!(
            Lexer::new("---- MODULE M ---- ----\nx == 1\n====\n").tokenize(),
            Lexer::new("---- MODULE M ----\nx == 1\n====\n").tokenize()
        );
    }

    #[test]
    fn an_unterminated_comment_is_an_error() {
        for input in [
            "x (* a",
            "x (* the opener \"(*\" is quoted *)\nInv == x",
            "x (* a (*) b *)",
            "x (* outer \\* (* inner\n*)",
        ] {
            let error = Lexer::new(input).tokenize().unwrap_err();
            assert!(error.contains("unterminated comment"), "{input:?}: {error}");
        }
    }

    #[test]
    fn a_unicode_operator_lexes_as_its_ascii_form() {
        for (symbol, ascii) in UNICODE_OPERATORS {
            let unicode = Lexer::new(&format!("a {symbol} b")).tokenize();
            let expected = Lexer::new(&format!("a {ascii} b")).tokenize();
            assert_eq!(unicode, expected, "{symbol} vs {ascii}");
            assert!(unicode.is_ok(), "{symbol}: {unicode:?}");
        }
    }

    #[test]
    fn a_long_line_lexes_in_linear_time() {
        let elements: Vec<String> = (0..200_000).map(|n| n.to_string()).collect();
        let input = format!("S == <<{}>>", elements.join(", "));
        let started = std::time::Instant::now();
        let tokens = Lexer::new(&input).tokenize().unwrap();
        assert_eq!(tokens.len(), 2 * elements.len() + 4);
        assert!(started.elapsed().as_secs() < 5, "{:?}", started.elapsed());
    }

    #[test]
    fn fewer_than_four_dashes_do_not_open_a_module() {
        let tokens = Lexer::new("x == 1\n- MODULE M\n").tokenize().unwrap();
        assert_eq!(tokens[3], Token::Minus, "{tokens:?}");
        assert_eq!(tokens[4], Token::Module, "{tokens:?}");
    }

    #[test]
    fn separators_on_one_line_lex_in_linear_time() {
        let input = format!("Inv == TRUE {}", "---- ".repeat(200_000));
        let started = std::time::Instant::now();
        let tokens = Lexer::new(&input).tokenize().unwrap();
        assert_eq!(tokens.len(), 4);
        assert!(started.elapsed().as_secs() < 5, "{:?}", started.elapsed());
    }

    #[test]
    fn an_unknown_string_escape_is_an_error() {
        let error = Lexer::new(r#""a\qb""#).tokenize().unwrap_err();
        assert!(error.contains("unknown escape"), "{error}");
    }

    #[test]
    fn lex_leading_underscore_identifier() {
        let mut lexer = Lexer::new("Bump(__n)");
        let tokens = lexer.tokenize().unwrap();
        assert_eq!(
            tokens,
            vec![
                Token::Ident("Bump".into()),
                Token::LParen,
                Token::Ident("__n".into()),
                Token::RParen,
                Token::Eof,
            ]
        );
    }

    #[test]
    fn lex_less_than_before_digit_is_comparison() {
        // `x<5` is the less-than operator applied to a number, not a proof step.
        let mut lexer = Lexer::new("x<5");
        let tokens = lexer.tokenize().unwrap();
        assert_eq!(
            tokens,
            vec![
                Token::Ident("x".into()),
                Token::Lt,
                Token::Int(5),
                Token::Eof,
            ]
        );
    }

    #[test]
    fn lex_proof_step_requires_closing_angle() {
        // A real proof step keeps its mandatory `>` (and trailing label).
        let mut lexer = Lexer::new("<3>2.");
        assert_eq!(
            lexer.tokenize().unwrap(),
            vec![Token::ProofStep, Token::Eof]
        );
        // Bare `<3>` too.
        let mut lexer = Lexer::new("<1>");
        assert_eq!(
            lexer.tokenize().unwrap(),
            vec![Token::ProofStep, Token::Eof]
        );
    }

    #[test]
    fn lex_bare_underscore_is_placeholder() {
        let mut lexer = Lexer::new("Op(_, _)");
        let tokens = lexer.tokenize().unwrap();
        assert_eq!(
            tokens,
            vec![
                Token::Ident("Op".into()),
                Token::LParen,
                Token::Underscore,
                Token::Comma,
                Token::Underscore,
                Token::RParen,
                Token::Eof,
            ]
        );
    }

    #[test]
    fn lex_box_subscript_keeps_underscore() {
        let mut lexer = Lexer::new("[][Next]_vars");
        let tokens = lexer.tokenize().unwrap();
        assert_eq!(
            tokens,
            vec![
                Token::Always,
                Token::LBracket,
                Token::Ident("Next".into()),
                Token::RBracket,
                Token::Underscore,
                Token::Ident("vars".into()),
                Token::Eof,
            ]
        );
    }

    #[test]
    fn lex_basic() {
        let mut lexer = Lexer::new("x' = 1 /\\ y \\in {1, 2}");
        let tokens = lexer.tokenize().unwrap();
        assert_eq!(
            tokens,
            vec![
                Token::Ident("x".into()),
                Token::Prime,
                Token::Eq,
                Token::Int(1),
                Token::And,
                Token::Ident("y".into()),
                Token::In,
                Token::LBrace,
                Token::Int(1),
                Token::Comma,
                Token::Int(2),
                Token::RBrace,
                Token::Eof,
            ]
        );
    }

    #[test]
    fn a_backslash_takes_the_longest_predefined_operator_name() {
        let lexed = |input: &str| Lexer::new(input).tokenize().unwrap();
        let ident = |name: &str| Token::Ident(name.into());
        assert_eq!(
            lexed("S\\used"),
            vec![ident("S"), Token::SetMinus, ident("used"), Token::Eof]
        );
        assert_eq!(
            lexed("S\\intersect T"),
            vec![ident("S"), Token::Intersect, ident("T"), Token::Eof]
        );
        assert_eq!(
            lexed("x\\inner"),
            vec![ident("x"), Token::In, ident("ner"), Token::Eof]
        );
        assert_eq!(
            lexed("\\exists \\forall \\notin \\subseteq \\sqsubseteq \\equiv"),
            vec![
                Token::Exists,
                Token::Forall,
                Token::NotIn,
                Token::Subseteq,
                Token::SqSubseteq,
                Token::Equiv,
                Token::Eof
            ]
        );
        assert_eq!(
            lexed("s\\o t \\odot \\prec \\b101 \\o17 \\hFF"),
            vec![
                ident("s"),
                Token::Concat,
                ident("t"),
                Token::CustomOp("odot".into()),
                Token::CustomOp("prec".into()),
                Token::Int(5),
                Token::Int(15),
                Token::Int(255),
                Token::Eof
            ]
        );
    }

    #[test]
    fn lex_operators() {
        let mut lexer = Lexer::new("<< >> .. |-> == <= >= => \\union \\E \\A");
        let tokens = lexer.tokenize().unwrap();
        assert_eq!(
            tokens,
            vec![
                Token::LAngle,
                Token::RAngle,
                Token::DotDot,
                Token::MapsTo,
                Token::EqEq,
                Token::Le,
                Token::Ge,
                Token::Implies,
                Token::Union,
                Token::Exists,
                Token::Forall,
                Token::Eof,
            ]
        );
    }

    #[test]
    fn lex_comment() {
        let mut lexer = Lexer::new("x \\* comment\n y (* block *) z");
        let tokens = lexer.tokenize().unwrap();
        assert_eq!(
            tokens,
            vec![
                Token::Ident("x".into()),
                Token::Ident("y".into()),
                Token::Ident("z".into()),
                Token::Eof,
            ]
        );
    }
}
