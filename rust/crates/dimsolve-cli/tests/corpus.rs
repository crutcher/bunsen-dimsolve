//! Runs the repository's conformance corpus.

use std::path::Path;

use dimsolve_cli::conformance::Corpus;

#[test]
fn the_conformance_corpus_passes() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../conformance");
    let report = Corpus::load(&dir)
        .and_then(|c| c.run())
        .expect("the corpus reads");
    assert!(report.ok(), "{report}");
    assert!(report.passed() > 0, "{report}");
}
