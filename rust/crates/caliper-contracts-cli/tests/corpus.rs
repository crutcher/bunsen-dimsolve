//! Runs the repository's conformance corpus, under the default target config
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
use caliper_contracts_cli::conformance::Corpus;

fn corpus_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../conformance-v1")
}

#[test]
fn the_conformance_corpus_passes() {
    let report = Corpus::load(&corpus_dir())
        .and_then(|c| c.run())
        .expect("the corpus reads");
    assert!(report.ok(), "{report}");
    assert!(report.passed() > 0, "{report}");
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
    for target in &targets {
        let report = corpus.run_under(target).expect("the corpus reads");
        assert!(report.ok(), "{report}");
        assert!(report.passed() > 0, "{report}");
    }
}
