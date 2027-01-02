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
fn different_bytes_of_strings_stay_different() {
    let spec = |second: &'static [u8]| {
        code(
            "string",
            &[HEADER, b"Inv == \"\xe9\" # \"", second, b"\"\n", BODY],
            &[CFG, b"INVARIANT Inv\n"],
        )
    };
    assert_eq!(spec(b"\xe8"), Some(0));
    assert_eq!(spec(b"\xe9"), Some(12));
    assert_eq!(spec("é".as_bytes()), Some(0));
    assert_eq!(spec("\u{f7e9}".as_bytes()), Some(0));
    assert_eq!(spec("\u{e9e9}".as_bytes()), Some(0));
}

#[test]
fn a_byte_that_is_not_utf8_is_one_element_of_a_string() {
    let invariants: [&[u8]; 4] = [
        b"Len(\"caf\xe9\") = 4",
        b"SubSeq(\"caf\xe9s\", 5, 5) = \"s\"",
        b"Tail(\"\xe9s\") = \"s\"",
        b"SubSeq(\"\xe9\", 1, 1) # SubSeq(\"\xe8\", 1, 1)",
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
fn a_byte_that_is_not_utf8_takes_one_column() {
    let bullets: &[u8] = b"Inv == ~ (* caf\xe9 *) /\\ x = 1\n                    /\\ x = 2\n";
    let spec = [
        HEADER,
        b"VARIABLE x\n",
        bullets,
        &BODY[b"VARIABLE x\n".len()..],
    ];
    let found = code("column", &spec, &[CFG, b"INVARIANT Inv\n"]);
    assert_eq!(found, Some(0));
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
