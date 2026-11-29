//! End-to-end tests for the Lava compiler.
//!
//! Every suite in `tests/suites/*.test` holds many cases. Each case is compiled
//! and run with the real compiler binary in its own temporary directory, then
//! its output or compile error is compared against the expectation.
//!
//! Suite format:
//!
//! ```text
//! === name of the case
//! <source of main.lv>
//! --- file math.lv
//! <source of another module, optional and repeatable>
//! --- output
//! <exact expected stdout of the program>
//! ```
//!
//! Instead of `--- output` a case can end with `--- error` followed by text the
//! compiler's error message has to contain, or with `--- lint` followed by the
//! exact warnings of `lava lint`, one per line like
//! `main.lv:3:7 unused_variable: variable 'x' is never used`.

use std::{fs, path::{Path, PathBuf}, process::Command};

/// What a case expects from compiling and running it.
enum Expected {
    /// The program compiles, runs and prints exactly this.
    Output(String),
    /// Compiling fails with an error message containing this.
    Error(String),
    /// The linter prints exactly these warnings.
    Lint(String),
}

struct Case {
    name: String,
    /// File name and source of every module, `main.lv` first.
    files: Vec<(String, String)>,
    expected: Expected,
}

/// Splits a suite file into its cases.
///
/// # Panics
///
/// Panics if a case has no `--- output` or `--- error` section.
fn parse_suite(text: &str) -> Vec<Case> {
    let mut cases = Vec::new();

    for block in text.split("\n=== ").map(|b| b.trim_start_matches("=== ")) {
        if block.trim().is_empty() {
            continue;
        }
        let (name, body) = block.split_once('\n').unwrap_or((block, ""));
        let name = name.trim().to_string();

        // Sections start with a "--- " line, the first one is main.lv without a header
        let mut sections: Vec<(String, String)> = vec![("file main.lv".to_string(), String::new())];
        for line in body.lines() {
            match line.strip_prefix("--- ") {
                Some(header) => sections.push((header.trim().to_string(), String::new())),
                None => {
                    let content = &mut sections.last_mut().unwrap().1;
                    content.push_str(line);
                    content.push('\n');
                }
            }
        }

        let mut files = Vec::new();
        let mut expected = None;
        for (header, content) in sections {
            if let Some(file) = header.strip_prefix("file ") {
                files.push((file.trim().to_string(), content));
            } else if header == "output" {
                expected = Some(Expected::Output(content));
            } else if header == "error" {
                expected = Some(Expected::Error(content.trim().to_string()));
            } else if header == "lint" {
                expected = Some(Expected::Lint(content));
            } else {
                panic!("case '{}': unknown section '--- {}'", name, header);
            }
        }

        let expected = expected.unwrap_or_else(|| panic!("case '{}' has no '--- output' or '--- error' section", name));
        cases.push(Case { name, files, expected });
    }

    cases
}

/// Compiles and runs `case`, returns a description of what went wrong if it
/// didn't behave as expected.
fn run_case(suite: &str, index: usize, case: &Case) -> Result<(), String> {
    let dir = std::env::temp_dir().join(format!("lava-test-{}-{}-{}", std::process::id(), suite, index));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    for (file, source) in &case.files {
        fs::write(dir.join(file), source).unwrap();
    }

    let args: &[&str] = if matches!(case.expected, Expected::Lint(_)) { &["lint"] } else { &["run"] };
    let result = Command::new(env!("CARGO_BIN_EXE_lava"))
        .args(args)
        .current_dir(&dir)
        .output()
        .expect("failed to start the compiler");
    let _ = fs::remove_dir_all(&dir);

    let stdout = String::from_utf8_lossy(&result.stdout);
    let stderr = String::from_utf8_lossy(&result.stderr);

    match &case.expected {
        Expected::Output(expected) => {
            // A program may stop with an error itself, like a failed bounds check, so
            // only a mismatching output counts
            if normalize(&stdout) != normalize(expected) {
                return Err(format!("expected output:\n{}\ngot:\n{}\nerrors:\n{}", normalize(expected), normalize(&stdout), stderr.trim()));
            }
        }
        Expected::Error(expected) => {
            if result.status.success() {
                return Err(format!("expected error containing '{}', but it compiled and printed:\n{}", expected, stdout.trim()));
            }
            if !stderr.contains(expected.as_str()) {
                return Err(format!("expected error containing '{}', got:\n{}", expected, stderr.trim()));
            }
        }
        Expected::Lint(expected) => {
            if !result.status.success() {
                return Err(format!("expected the program to lint, but it has an error:\n{}", stderr.trim()));
            }
            let got = lint_lines(&stdout);
            if got != normalize(expected) {
                return Err(format!("expected warnings:\n{}\ngot:\n{}", normalize(expected), got));
            }
        }
    }
    Ok(())
}

/// The warnings in the output of `lava lint`, one per line like
/// `main.lv:3:7 unused_variable: variable 'x' is never used`.
fn lint_lines(output: &str) -> String {
    let mut lines = Vec::new();
    let mut warning = None;
    for line in output.lines() {
        if let Some(rest) = line.strip_prefix("warning: ") {
            let (message, code) = rest.rsplit_once(" [").unwrap_or((rest, ""));
            warning = Some((message.to_string(), code.trim_end_matches(']').to_string()));
        } else if let (Some(position), Some((message, code))) = (line.trim().strip_prefix("--> "), &warning) {
            lines.push(format!("{} {}: {}", position, code, message));
            warning = None;
        }
    }
    lines.join("\n")
}

/// Drops trailing whitespace of every line and trailing empty lines.
fn normalize(text: &str) -> String {
    text.lines().map(str::trim_end).collect::<Vec<_>>().join("\n").trim_end().to_string()
}

/// Runs every case of `tests/suites/<suite>.test` and fails with a report of
/// all cases that didn't behave as expected.
fn run_suite(suite: &str) {
    let path: PathBuf = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/suites").join(format!("{}.test", suite));
    let text = fs::read_to_string(&path).unwrap_or_else(|_| panic!("can't read {}", path.display()));
    let cases = parse_suite(&text);
    assert!(!cases.is_empty(), "suite '{}' has no cases", suite);

    let failures: Vec<String> = cases.iter().enumerate()
        .filter_map(|(i, case)| run_case(suite, i, case).err().map(|e| format!("--- {}\n{}", case.name, e)))
        .collect();

    if !failures.is_empty() {
        panic!("{} of {} cases in '{}' failed:\n\n{}", failures.len(), cases.len(), suite, failures.join("\n\n"));
    }
}

#[test] fn arithmetic()  { run_suite("arithmetic"); }
#[test] fn arrays()      { run_suite("arrays"); }
#[test] fn basics()      { run_suite("basics"); }
#[test] fn buffer()      { run_suite("buffer"); }
#[test] fn casts()       { run_suite("casts"); }
#[test] fn classes()     { run_suite("classes"); }
#[test] fn control_flow() { run_suite("control_flow"); }
#[test] fn conversions() { run_suite("conversions"); }
#[test] fn enums()       { run_suite("enums"); }
#[test] fn errors()      { run_suite("errors"); }
#[test] fn functions()   { run_suite("functions"); }
#[test] fn generics()    { run_suite("generics"); }
#[test] fn generic_types() { run_suite("generic_types"); }
#[test] fn globals()     { run_suite("globals"); }
#[test] fn lambdas()     { run_suite("lambdas"); }
#[test] fn lint()        { run_suite("lint"); }
#[test] fn list_patterns() { run_suite("list_patterns"); }
#[test] fn logic()       { run_suite("logic"); }
#[test] fn main_function() { run_suite("main"); }
#[test] fn option_result() { run_suite("option_result"); }
#[test] fn std()         { run_suite("std"); }
#[test] fn strings()     { run_suite("strings"); }
#[test] fn matching()    { run_suite("matching"); }
#[test] fn modules()     { run_suite("modules"); }
#[test] fn mutability()  { run_suite("mutability"); }
#[test] fn negation()    { run_suite("negation"); }
#[test] fn numbers()     { run_suite("numbers"); }
#[test] fn owning_classes() { run_suite("owning_classes"); }
#[test] fn refs()        { run_suite("refs"); }
#[test] fn shared()      { run_suite("shared"); }
#[test] fn traits()      { run_suite("traits"); }
#[test] fn tuples()      { run_suite("tuples"); }
#[test] fn unique()      { run_suite("unique"); }
#[test] fn vector()      { run_suite("vector"); }
