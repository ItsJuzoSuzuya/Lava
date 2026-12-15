//! Builds and runs whole programs with the `lava` command and checks what they do.

use std::{fs, path::Path, process::Command};

#[test]
fn main_gets_every_argument_and_sets_the_exit_code() {
    let dir = std::env::temp_dir().join(format!("lava-main-args-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("main.lv"), "import std::env;

func main() -> int32 {
  mut arguments = env::args();
  let count = arguments.len() as int32;
  // The first one is the program itself
  arguments.next();
  while true {
    match arguments.next() {
      Option::Some(argument) => print(argument),
      Option::None => break,
    }
  }
  return count;
}
").unwrap();

    let output = Command::new(env!("CARGO_BIN_EXE_lava"))
        .args(["run", "--", "first", "two words", "--flag"])
        .current_dir(&dir)
        .output()
        .expect("failed to start lava");
    assert_eq!(String::from_utf8_lossy(&output.stdout), "first\ntwo words\n--flag\n");
    assert_eq!(output.status.code(), Some(4));
    let _ = fs::remove_dir_all(dir);
}

/// Opened on its own, like in the editor, a standard library module may use
/// the built-ins only the standard library has.
#[test]
fn standard_library_files_check_on_their_own() {
    let std_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/std");
    for entry in fs::read_dir(&std_dir).unwrap() {
        let path = entry.unwrap().path();
        let output = Command::new(env!("CARGO_BIN_EXE_lava"))
            .arg("lint")
            .arg(&path)
            .output()
            .expect("failed to start lava");
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(output.status.success() && stdout.contains("0 errors, 0 warnings"), "{}:\n{}{}",
            path.display(), stdout, String::from_utf8_lossy(&output.stderr));
    }
}
