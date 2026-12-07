//! scheme-testing-25: the `verify` binary exits 0 for a valid signature, 1 for an invalid
//! one, and 2 for a wrong argument count or an unreadable file.
use std::{fs, path::Path, process::Command};

fn run(arguments: &[&Path]) -> i32 {
    Command::new(env!("CARGO_BIN_EXE_verify"))
        .args(arguments)
        .output()
        .unwrap()
        .status
        .code()
        .unwrap()
}

#[test]
fn exit_codes_follow_the_documented_contract() {
    let vectors = Path::new(env!("CARGO_MANIFEST_DIR")).join("vectors");
    let (key, message, signature) = (
        vectors.join("pk.bin"),
        vectors.join("130.msg"),
        vectors.join("130.sig"),
    );
    assert_eq!(run(&[&key, &message, &signature]), 0);
    assert_eq!(run(&[&key, &vectors.join("131.msg"), &signature]), 1);

    let mut changed = fs::read(&signature).unwrap();
    changed[100] ^= 1;
    let edited = Path::new(env!("CARGO_TARGET_TMPDIR")).join("cli-edited.sig");
    fs::write(&edited, changed).unwrap();
    assert_eq!(run(&[&key, &message, &edited]), 1);

    assert_eq!(run(&[]), 2);
    assert_eq!(run(&[&key, &message]), 2);
    assert_eq!(run(&[&key, &message, &signature, &signature]), 2);
    let missing = vectors.join("no-such-file.sig");
    assert_eq!(run(&[&key, &message, &missing]), 2);
    assert_eq!(run(&[&vectors, &message, &signature]), 2);
}
