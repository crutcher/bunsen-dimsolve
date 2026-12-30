//! The `caliper` command line.

use std::{
    path::Path,
    process::ExitCode,
};

use caliper_contracts::{
    determine::implemented_profile,
    profile::Profile,
    result::try_run_case_under,
    strategy::TargetConfig,
};
use caliper_contracts_cli::conformance::Corpus;

const USAGE: &str = "usage: caliper <command> [options]

commands:
  run CASE [PROFILE]   print the result of a case, at PROFILE (default: the implementation's)
  conformance DIR      run the conformance corpus under DIR
  help                 print this message

options, for run and conformance:
  --strategies LIST    the strategies a compile may use, in order, separated by commas:
                       reference, factored, fast-reject (default: reference)
  --select first|all   keep the first strategy's section, or every one's (default: first)";

/// The arguments, with the target config's options taken out.
fn split_options(args: &[String]) -> Result<(Vec<&str>, TargetConfig), String> {
    let mut rest = Vec::new();
    let mut strategies = "reference";
    let mut select = "first";
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--strategies" => {
                strategies = it.next().ok_or("--strategies needs a list")?;
            }
            "--select" => {
                select = it.next().ok_or("--select needs `first` or `all`")?;
            }
            other => {
                if let Some(v) = other.strip_prefix("--strategies=") {
                    strategies = v;
                } else if let Some(v) = other.strip_prefix("--select=") {
                    select = v;
                } else {
                    rest.push(other);
                }
            }
        }
    }
    let target = TargetConfig::try_parse(strategies, select).map_err(|e| e.to_string())?;
    Ok((rest, target))
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (args, target) = match split_options(&args) {
        Ok(split) => split,
        Err(e) => {
            eprintln!("caliper: {e}\n\n{USAGE}");
            return ExitCode::from(2);
        }
    };
    match args.as_slice() {
        [] | ["help"] | ["--help"] | ["-h"] => {
            println!("caliper, profile {}\n\n{USAGE}", implemented_profile());
            ExitCode::SUCCESS
        }
        ["run", case] => run(case, &implemented_profile().label(), &target),
        ["run", case, profile] => run(case, profile, &target),
        ["conformance", dir] => conformance(dir, &target),
        _ => {
            eprintln!("caliper: unknown command `{}`\n\n{USAGE}", args.join(" "));
            ExitCode::from(2)
        }
    }
}

fn run(
    case: &str,
    label: &str,
    target: &TargetConfig,
) -> ExitCode {
    let Some(profile) = Profile::parse_label(label) else {
        eprintln!("caliper: `{label}` is not a profile label, such as L0 or L5-latent");
        return ExitCode::from(2);
    };
    let text = match std::fs::read_to_string(case) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("caliper: {case}: {e}");
            return ExitCode::from(2);
        }
    };
    match try_run_case_under(&text, &profile, target) {
        Ok(doc) => {
            print!("{}", doc.to_yaml());
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("caliper: {e}");
            ExitCode::FAILURE
        }
    }
}

fn conformance(
    dir: &str,
    target: &TargetConfig,
) -> ExitCode {
    let report = Corpus::load(Path::new(dir)).and_then(|corpus| corpus.run_under(target));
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
            eprintln!("caliper: {dir}: {e}");
            ExitCode::from(2)
        }
    }
}
