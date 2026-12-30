//! Checks the repository's conformance corpus, under the default target config
//! and under each strategy.

use std::path::{
    Path,
    PathBuf,
};

use caliper_contracts::strategy::{
    Select,
    Strategy,
    TargetConfig,
};
use caliper_contracts_cli::conformance::{
    Corpus,
    Options,
    check,
};

fn corpus_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../conformance")
}

#[test]
fn the_conformance_corpus_passes() {
    let corpus = Corpus::load(&corpus_dir()).expect("the corpus reads");
    let report = check(&corpus, &Options::default()).expect("no selectors");
    assert!(report.ok(), "{report}");
    assert!(report.passed() > 100, "{report}");
    assert_eq!(report.passed(), report.cases.len(), "{report}");
}

/// Every strategy gives the reference's results: its outcomes, and, run again
/// through the reference strategy where it gives a bare rejection, its
/// reports.
#[test]
fn the_conformance_corpus_passes_under_every_strategy() {
    let corpus = Corpus::load(&corpus_dir()).expect("the corpus reads");
    let mut targets: Vec<TargetConfig> = Strategy::ALL
        .iter()
        .map(|s| TargetConfig::of(&[*s], Select::First))
        .collect();
    targets.push(TargetConfig::of(
        &[
            Strategy::FastReject,
            Strategy::Factored,
            Strategy::Reference,
        ],
        Select::All,
    ));
    for target in targets {
        let options = Options {
            target,
            ..Options::default()
        };
        let report = check(&corpus, &options).expect("no selectors");
        assert!(report.ok(), "{report}");
        assert_eq!(report.passed(), report.cases.len(), "{report}");
    }
}
