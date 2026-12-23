//! The `dimsolve` command line.

use std::process::ExitCode;

use dimsolve::profile::{
    Level,
    Profile,
};

const USAGE: &str = "usage: dimsolve <command>

commands:
  help    print this message";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        None | Some("help") | Some("--help") | Some("-h") => {
            println!(
                "dimsolve, profile {}\n\n{USAGE}",
                Profile::of_level(Level::L0)
            );
            ExitCode::SUCCESS
        }
        Some(other) => {
            eprintln!("dimsolve: unknown command `{other}`\n\n{USAGE}");
            ExitCode::from(2)
        }
    }
}
