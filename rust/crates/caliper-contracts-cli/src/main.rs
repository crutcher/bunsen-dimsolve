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
use caliper_contracts_cli::conformance::{
    Corpus,
    Kind,
    Options,
    Selector,
    check,
};

const USAGE: &str = "usage: caliper <command> [options]

commands:
  run CASE [PROFILE]   print the result of a case, at PROFILE (default: the implementation's)
  conformance DIR [SEL]...
                       check the conformance corpus under DIR, or the cases and parts the
                       selectors name: a glob over case ids, <group>/<name>, then, after a
                       colon, one part: normalized, resolved, compiled, compiled/<label>,
                       tests or tests/<glob>
  help                 print this message

options, for run and conformance:
  --strategies LIST    the strategies a compile may use, in order, separated by commas:
                       reference, factored, fast-reject (default: reference)
  --select first|all   keep the first strategy's section, or every one's (default: first)

options, for conformance:
  --only KIND          report only differences of this kind, repeated for more: index,
                       normalized, resolved, compiled, level, outcome, report
  --format text|yaml   write the differences as text (default), or as a YAML list";

/// The options a command takes.
struct Flags {
    target: TargetConfig,
    only: Vec<Kind>,
    yaml: bool,
}

/// The arguments, with the options taken out.
fn split_options(args: &[String]) -> Result<(Vec<&str>, Flags), String> {
    let mut rest = Vec::new();
    let mut strategies = "reference";
    let mut select = "first";
    let mut only = Vec::new();
    let mut format = "text";
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let (flag, inline) = match a.split_once('=') {
            Some((f, v)) if f.starts_with("--") => (f, Some(v)),
            _ => (a.as_str(), None),
        };
        let mut value = |what: &str| -> Result<&str, String> {
            match inline {
                Some(v) => Ok(v),
                None => it
                    .next()
                    .map(String::as_str)
                    .ok_or(format!("{flag} needs {what}")),
            }
        };
        match flag {
            "--strategies" => strategies = value("a list")?,
            "--select" => select = value("`first` or `all`")?,
            "--only" => {
                let name = value("a kind")?;
                only.push(Kind::parse(name).ok_or(format!("`{name}` is not a kind"))?);
            }
            "--format" => format = value("`text` or `yaml`")?,
            other => rest.push(other),
        }
    }
    let target = TargetConfig::try_parse(strategies, select).map_err(|e| e.to_string())?;
    let yaml = match format {
        "text" => false,
        "yaml" => true,
        other => return Err(format!("`{other}` is not a format: text or yaml")),
    };
    Ok((rest, Flags { target, only, yaml }))
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (args, flags) = match split_options(&args) {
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
        ["run", case] => run(case, &implemented_profile().label(), &flags.target),
        ["run", case, profile] => run(case, profile, &flags.target),
        ["conformance", dir, selectors @ ..] => conformance(dir, selectors, &flags),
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
    selectors: &[&str],
    flags: &Flags,
) -> ExitCode {
    let selectors: Result<Vec<Selector>, String> =
        selectors.iter().map(|s| Selector::try_parse(s)).collect();
    let selectors = match selectors {
        Ok(s) => s,
        Err(e) => {
            eprintln!("caliper: {e}");
            return ExitCode::from(2);
        }
    };
    let corpus = match Corpus::load(Path::new(dir)) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("caliper: {dir}: {e}");
            return ExitCode::from(2);
        }
    };
    let options = Options {
        target: flags.target.clone(),
        selectors,
        only: flags.only.iter().copied().collect(),
    };
    match check(&corpus, &options) {
        Ok(report) => {
            if flags.yaml {
                print!("{}", report.to_yaml());
            } else {
                println!("{report}");
            }
            if report.ok() {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Err(e) => {
            eprintln!("caliper: {e}");
            ExitCode::from(2)
        }
    }
}
