//! The modules of tla2tools and CommunityModules load without a file next to the spec, also
//! when the spec uses none of their operators (#220, #227).

use std::process::Command;

const STANDARD: [&str; 11] = [
    "Naturals",
    "Integers",
    "Sequences",
    "FiniteSets",
    "Bags",
    "TLC",
    "Reals",
    "Randomization",
    "TLCExt",
    "Toolbox",
    "Json",
];

const COMMUNITY: [&str; 8] = [
    "SequencesExt",
    "FiniteSetsExt",
    "Functions",
    "Folds",
    "BagsExt",
    "Graphs",
    "Relation",
    "CSV",
];

fn assert_loads(module: &str) {
    assert_loads_with(module, "", "");
}

/// `init` and `next` are conjuncts about the variables that `module` declares.
fn assert_loads_with(module: &str, init: &str, next: &str) {
    let folder = std::env::temp_dir().join(format!("tla-bundled-{}-{module}", std::process::id()));
    std::fs::create_dir_all(&folder).expect("create the spec folder");
    std::fs::write(
        folder.join("Uses.tla"),
        format!(
            "---- MODULE Uses ----\nEXTENDS Naturals, {module}\nVARIABLE x\nInit == x = 0{init}\n\
             Next == x < 3 /\\ x' = x + 1{next}\nBelowTen == x < 10\n====\n"
        ),
    )
    .expect("write the spec");
    std::fs::write(
        folder.join("Uses.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT BelowTen\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write the cfg");
    let output = Command::new(env!("CARGO_BIN_EXE_tla"))
        .current_dir(&folder)
        .arg("Uses.tla")
        .output()
        .expect("run tla");
    std::fs::remove_dir_all(&folder).expect("remove the spec folder");
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(0), "{module}: {report}");
    assert!(
        report.contains("4 distinct states found"),
        "{module}: {report}"
    );
}

#[test]
fn the_standard_modules_of_tla2tools_load() {
    STANDARD.into_iter().for_each(assert_loads);
}

/// `RealTime` declares the variable `now`, so a spec that extends it gives `now` its values.
#[test]
fn the_real_time_module_adds_its_variable() {
    assert_loads_with("RealTime", " /\\ now = 0", " /\\ UNCHANGED now");
}

#[test]
fn the_community_modules_load() {
    COMMUNITY.into_iter().for_each(assert_loads);
}
