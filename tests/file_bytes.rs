use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn folder(name: &str) -> PathBuf {
    let folder = std::env::temp_dir().join(format!("tla-file-bytes-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&folder).expect("create folder");
    folder
}

fn write(folder: &Path, file: &str, parts: &[&[u8]]) {
    std::fs::write(folder.join(file), parts.concat()).expect("write file");
}

fn check(folder: &Path, spec: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg(folder.join(spec))
        .arg("--allow-deadlock")
        .output()
        .expect("run tla")
}

fn code(name: &str, spec: &[&[u8]], cfg: &[&[u8]]) -> Option<i32> {
    let folder = folder(name);
    write(&folder, "S.tla", spec);
    write(&folder, "S.cfg", cfg);
    let output = check(&folder, "S.tla");
    std::fs::remove_dir_all(&folder).expect("remove folder");
    output.status.code()
}

const MARK: &[u8] = b"\xef\xbb\xbf";
const HEADER: &[u8] = b"---- MODULE S ----\n";
const BODY: &[u8] = b"VARIABLE x\nInit == x = 1\nNext == UNCHANGED x\n====\n";
const CFG: &[u8] = b"INIT Init\nNEXT Next\n";

#[test]
fn a_byte_order_mark_is_skipped_at_the_start_of_a_module_only() {
    assert_eq!(code("mark", &[MARK, HEADER, BODY], &[CFG]), Some(0));
    assert_eq!(
        code("mark-inside", &[HEADER, MARK, BODY], &[CFG]),
        Some(150)
    );
    assert_eq!(code("mark-cfg", &[HEADER, BODY], &[MARK, CFG]), Some(151));
}

#[test]
fn a_byte_that_is_not_utf8_is_accepted() {
    let comment: &[u8] = b"\\* caf\xe9\n";
    assert_eq!(code("comment", &[HEADER, comment, BODY], &[CFG]), Some(0));
    assert_eq!(
        code("before", &[b"caf\xe9\n", HEADER, BODY], &[CFG]),
        Some(0)
    );
    assert_eq!(code("cfg", &[HEADER, BODY], &[comment, CFG]), Some(0));
}

#[test]
fn a_byte_that_is_not_utf8_is_an_error_in_code() {
    for byte in [b"\xe9", b"\xa0", b"\x85", b"\xac", b"\xd7"] {
        let definition = [b"A == 1 ", &byte[..], b"\n"].concat();
        assert_eq!(
            code("code", &[HEADER, &definition, BODY], &[CFG]),
            Some(150),
            "{byte:?}"
        );
    }
}

#[test]
fn a_byte_that_is_not_utf8_is_the_replacement_character_in_a_string() {
    let equals = |second: &[u8]| {
        code(
            "string",
            &[HEADER, b"Inv == \"\xe9\" = \"", second, b"\"\n", BODY],
            &[CFG, b"INVARIANT Inv\n"],
        )
    };
    assert_eq!(equals("\u{fffd}".as_bytes()), Some(0));
    assert_eq!(equals(b"\xe2\x82"), Some(0));
    assert_eq!(equals("é".as_bytes()), Some(12));
    assert_eq!(equals("\u{e9e9}".as_bytes()), Some(12));
}

#[test]
fn a_scenario_file_is_read_like_a_spec() {
    let folder = folder("scenario");
    write(
        &folder,
        "S.tla",
        &[
            HEADER,
            b"VARIABLE x\nInit == x = \"\"\nNext == x = \"\" /\\ x' = \"\xe9\"\n====\n",
        ],
    );
    write(&folder, "S.cfg", &[CFG]);
    write(&folder, "steps.txt", &[b"step: x' = \"\xe9\"\n"]);
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .arg(folder.join("S.tla"))
        .arg("--scenario")
        .arg(format!("@{}", folder.join("steps.txt").display()))
        .output()
        .expect("run tla");
    std::fs::remove_dir_all(&folder).expect("remove folder");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

#[test]
fn a_byte_that_is_not_utf8_is_one_element_of_a_string() {
    let invariants: [&[u8]; 8] = [
        b"Len(\"caf\xe9\") = 4",
        b"SubSeq(\"caf\xe9s\", 5, 5) = \"s\"",
        b"Tail(\"\xe9s\") = \"s\"",
        b"Len(\"caf\xe2\x82\") = 4",
        b"Len(\"a\xed\xa0\x80z\") = 3",
        b"Len(\"a\xed\xa0z\") = 3",
        b"Len(\"\xed\xa0\xbd\xed\xb8\x80\") = 2",
        b"Len(\"\xe0\x80\xaf\") = 3",
    ];
    for invariant in invariants {
        let spec = [
            HEADER,
            b"EXTENDS Sequences\nInv == ",
            invariant,
            b"\n",
            BODY,
        ];
        let found = code("element", &spec, &[CFG, b"INVARIANT Inv\n"]);
        assert_eq!(found, Some(0), "{}", invariant.escape_ascii());
    }
}

#[test]
fn what_is_read_as_one_character_takes_one_column() {
    let next_line = b" *) /\\ x = 1\n                 /\\ x = 2\n";
    for character in [&b"\xe9"[..], b"\xe2\x82", "\u{e9e9}".as_bytes(), b"z"] {
        let spec = [
            HEADER,
            b"VARIABLE x\n",
            b"Inv == ~ (* ",
            character,
            next_line,
            &BODY[b"VARIABLE x\n".len()..],
        ];
        let found = code("column", &spec, &[CFG, b"INVARIANT Inv\n"]);
        assert_eq!(found, Some(0), "{}", character.escape_ascii());
    }
}

#[test]
fn an_imported_module_is_read_like_the_root() {
    let folder = folder("import");
    write(
        &folder,
        "S.tla",
        &[HEADER, b"EXTENDS M\nI == INSTANCE N\n", BODY],
    );
    write(
        &folder,
        "M.tla",
        &[MARK, b"---- MODULE M ----\n\\* caf\xe9\nA == 1\n====\n"],
    );
    write(
        &folder,
        "N.tla",
        &[MARK, b"---- MODULE N ----\nB == \"\xe9\"\n====\n"],
    );
    write(&folder, "S.cfg", &[CFG]);
    let output = check(&folder, "S.tla");
    std::fs::remove_dir_all(&folder).expect("remove folder");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

#[test]
fn a_file_named_like_a_standard_module_is_read_like_any_other() {
    let folder = folder("standard");
    write(
        &folder,
        "S.tla",
        &[HEADER, b"EXTENDS Bags\nInv == Mine = 1\n", BODY],
    );
    write(
        &folder,
        "Bags.tla",
        &[
            MARK,
            b"---- MODULE Bags ----\n\\* caf\xe9\nMine == 1\n====\n",
        ],
    );
    write(&folder, "S.cfg", &[CFG, b"INVARIANT Inv\n"]);
    let output = check(&folder, "S.tla");
    std::fs::remove_dir_all(&folder).expect("remove folder");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}
