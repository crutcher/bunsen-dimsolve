//! The `dimsolve` command line.

use std::{
    path::Path,
    process::ExitCode,
};

use dimsolve::{
    determine::implemented_profile,
    profile::Profile,
    result::try_run_case,
};
use dimsolve_cli::conformance::Corpus;

const USAGE: &str = "usage: dimsolve <command>

commands:
  run CASE [PROFILE]   print the result of a case, at PROFILE (default: the implementation's)
  conformance DIR      run the conformance corpus under DIR
  help                 print this message";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args.as_slice() {
        [] | ["help"] | ["--help"] | ["-h"] => {
            println!("dimsolve, profile {}\n\n{USAGE}", implemented_profile());
            ExitCode::SUCCESS
        }
        ["run", case] => run(case, &implemented_profile().label()),
        ["run", case, profile] => run(case, profile),
        ["conformance", dir] => conformance(dir),
        _ => {
            eprintln!("dimsolve: unknown command `{}`\n\n{USAGE}", args.join(" "));
            ExitCode::from(2)
        }
    }
}

fn run(
    case: &str,
    label: &str,
) -> ExitCode {
    let Some(profile) = Profile::parse_label(label) else {
        eprintln!("dimsolve: `{label}` is not a profile label, such as L0 or L5-latent");
        return ExitCode::from(2);
    };
    let text = match std::fs::read_to_string(case) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("dimsolve: {case}: {e}");
            return ExitCode::from(2);
        }
    };
    match try_run_case(&text, &profile) {
        Ok(doc) => {
            print!("{}", doc.to_yaml());
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("dimsolve: {e}");
            ExitCode::FAILURE
        }
    }
}

fn conformance(dir: &str) -> ExitCode {
    let report = Corpus::load(Path::new(dir)).and_then(|corpus| corpus.run());
    match report {
        Ok(report) => {
            println!("{report}");
            if report.ok() {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Err(e) => {
            eprintln!("dimsolve: {dir}: {e}");
            ExitCode::from(2)
        }
    }
}
