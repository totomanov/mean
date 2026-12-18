use super::args::DISQUALIFYING_LEAN_FLAGS;
use super::*;

fn s(items: &[&str]) -> Vec<String> {
    items.iter().map(|v| (*v).to_string()).collect()
}

#[test]
fn extract_single_lean_file_accepts_plain_and_benign_flags() {
    assert_eq!(
        extract_single_lean_file(&s(&["Foo.lean"])),
        Some("Foo.lean")
    );
    assert_eq!(
        extract_single_lean_file(&s(&["src/Math/Basic.lean"])),
        Some("src/Math/Basic.lean")
    );
    assert_eq!(
        extract_single_lean_file(&s(&["-j", "4", "Foo.lean"])),
        Some("Foo.lean")
    );
    assert_eq!(
        extract_single_lean_file(&s(&["--threads=4", "Foo.lean"])),
        Some("Foo.lean")
    );
    assert_eq!(
        extract_single_lean_file(&s(&["--", "Foo.lean"])),
        Some("Foo.lean")
    );
}

#[test]
fn extract_single_lean_file_rejects_disqualifying_flags_and_multi_file() {
    assert_eq!(extract_single_lean_file(&s(&[])), None);
    assert_eq!(extract_single_lean_file(&s(&["-"])), None);
    assert_eq!(
        extract_single_lean_file(&s(&["Foo.lean", "Bar.lean"])),
        None
    );
    assert_eq!(extract_single_lean_file(&s(&["Foo.lean", "extra"])), None);
    assert_eq!(extract_single_lean_file(&s(&["Foo.txt"])), None);

    for flag in DISQUALIFYING_LEAN_FLAGS {
        assert_eq!(
            extract_single_lean_file(&s(&[flag, "Foo.lean"])),
            None,
            "expected `{flag}` to disqualify single-file check"
        );
    }

    assert_eq!(
        extract_single_lean_file(&s(&["--setup=setup.json", "Foo.lean"])),
        None
    );
    assert_eq!(
        extract_single_lean_file(&s(&["--olean=Foo.olean", "Foo.lean"])),
        None
    );
    assert_eq!(
        extract_single_lean_file(&s(&["--ilean=Foo.ilean", "Foo.lean"])),
        None
    );
    assert_eq!(
        extract_single_lean_file(&s(&["-o", "Foo.olean", "Foo.lean"])),
        None
    );
}

#[test]
fn is_lake_env_single_lean_matches_only_single_file_env_lean() {
    assert_eq!(
        is_lake_env_single_lean(&s(&["env", "lean", "Foo.lean"])),
        Some("Foo.lean")
    );
    assert_eq!(
        is_lake_env_single_lean(&s(&["env", "lean", "-j", "2", "Dir/Bar.lean"])),
        Some("Dir/Bar.lean")
    );

    assert_eq!(is_lake_env_single_lean(&s(&["build"])), None);
    assert_eq!(is_lake_env_single_lean(&s(&["serve"])), None);
    assert_eq!(is_lake_env_single_lean(&s(&["env", "lean"])), None);
    assert_eq!(
        is_lake_env_single_lean(&s(&["env", "lean", "--version"])),
        None
    );
    assert_eq!(
        is_lake_env_single_lean(&s(&["env", "lean", "--stdin"])),
        None
    );
    assert_eq!(
        is_lake_env_single_lean(&s(&["env", "lean", "-o", "Foo.olean", "Foo.lean"])),
        None
    );
    assert_eq!(
        is_lake_env_single_lean(&s(&["env", "lean", "A.lean", "B.lean"])),
        None
    );
    assert_eq!(
        is_lake_env_single_lean(&s(&["env", "bash", "Foo.lean"])),
        None
    );
    assert!(is_lean_stdin_check(&s(&["--stdin"])));
    assert!(is_lean_stdin_check(&s(&["-j", "4", "--stdin"])));
    assert!(!is_lean_stdin_check(&s(&["--stdin", "Foo.lean"])));
    assert!(!is_lean_stdin_check(&s(&["--stdin", "--json"])));
    assert!(is_lake_env_stdin_lean(&s(&["env", "lean", "--stdin"])));
    assert!(!is_lake_env_stdin_lean(&s(&["env", "lean", "Foo.lean"])));
}
