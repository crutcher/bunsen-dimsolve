//! The conformance runner (`conformance/README.md`, Runners).
//!
//! [`Corpus::load`] finds every case and every result under a directory, and
//! checks the corpus is well formed: each result's label matches its profile,
//! every result has its case, and every case has a result. [`Corpus::run`] runs
//! each result at its own profile, compares it with the implementation's result
//! under the implementation's guarantees, and skips each result beyond the
//! implementation's profile, with the reason. [`Corpus::run_under`] does the
//! same under a target config: the strategies the compile may use.

use std::{
    collections::{
        BTreeMap,
        BTreeSet,
    },
    fmt,
    fs,
    io,
    path::{
        Path,
        PathBuf,
    },
};

use caliper_contracts::{
    determine::implemented_profile,
    doc::{
        Doc,
        compare,
    },
    profile::{
        Extension,
        Guarantee,
        Level,
        Profile,
    },
    result::{
        guarantees,
        try_run_case_under,
    },
    strategy::TargetConfig,
    yaml,
};

/// A result file of the corpus: its case, its label and its contents.
#[derive(Clone, Debug)]
pub struct ResultFile {
    /// The result's path.
    pub path: PathBuf,
    /// Its case's path.
    pub case: PathBuf,
    /// The label in its file name.
    pub label: String,
}

/// What is wrong with the corpus itself, as opposed to a result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Malformed {
    /// A result whose case is not there.
    NoCase(PathBuf),
    /// A case with no result.
    NoResult(PathBuf),
    /// A result that can't be read, or has no profile.
    Unreadable(PathBuf, String),
    /// A result whose label doesn't match its profile.
    Label(PathBuf, String, String),
}

impl fmt::Display for Malformed {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        match self {
            Malformed::NoCase(p) => write!(f, "{}: its case is missing", p.display()),
            Malformed::NoResult(p) => write!(f, "{}: the case has no result", p.display()),
            Malformed::Unreadable(p, why) => write!(f, "{}: {why}", p.display()),
            Malformed::Label(p, label, profile) => {
                write!(
                    f,
                    "{}: the label {label} doesn't match the profile {profile}",
                    p.display()
                )
            }
        }
    }
}

/// A result's outcome in a run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The implementation's result matches.
    Passed,
    /// It doesn't: the differences.
    Failed(Vec<String>),
    /// The result's profile is beyond the implementation's: the reason.
    Skipped(String),
}

/// The corpus, found and checked.
#[derive(Clone, Debug, Default)]
pub struct Corpus {
    /// The results, in path order, each with its expected document and profile.
    pub results: Vec<(ResultFile, Doc, Profile)>,
    /// What is wrong with the corpus.
    pub malformed: Vec<Malformed>,
}

/// A run's report: each result's verdict, and the corpus's problems.
#[derive(Clone, Debug, Default)]
pub struct Report {
    /// The target config the cases were compiled under.
    pub target: TargetConfig,
    /// Each result's path and verdict.
    pub verdicts: Vec<(PathBuf, Verdict)>,
    /// What is wrong with the corpus.
    pub malformed: Vec<Malformed>,
}

impl Report {
    /// The number of results with a verdict like this one's kind.
    fn count(
        &self,
        f: impl Fn(&Verdict) -> bool,
    ) -> usize {
        self.verdicts.iter().filter(|(_, v)| f(v)).count()
    }

    /// The number of results passed.
    pub fn passed(&self) -> usize {
        self.count(|v| matches!(v, Verdict::Passed))
    }

    /// The number of results failed.
    pub fn failed(&self) -> usize {
        self.count(|v| matches!(v, Verdict::Failed(_)))
    }

    /// The number of results skipped.
    pub fn skipped(&self) -> usize {
        self.count(|v| matches!(v, Verdict::Skipped(_)))
    }

    /// Whether the run passed: no result failed, and the corpus is well formed.
    pub fn ok(&self) -> bool {
        self.failed() == 0 && self.malformed.is_empty()
    }
}

impl fmt::Display for Report {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        for (path, verdict) in &self.verdicts {
            match verdict {
                Verdict::Passed => writeln!(f, "pass  {}", path.display())?,
                Verdict::Failed(diffs) => {
                    writeln!(f, "FAIL  {}", path.display())?;
                    for d in diffs {
                        writeln!(f, "        {d}")?;
                    }
                }
                Verdict::Skipped(_) => {}
            }
        }
        let mut reasons: BTreeMap<&str, usize> = BTreeMap::new();
        for (_, v) in &self.verdicts {
            if let Verdict::Skipped(why) = v {
                *reasons.entry(why).or_default() += 1;
            }
        }
        for (why, n) in &reasons {
            writeln!(f, "skip  {n} result(s): {why}")?;
        }
        for m in &self.malformed {
            writeln!(f, "MALFORMED  {m}")?;
        }
        let guarantees: Vec<&str> = guarantees().iter().map(|g: &Guarantee| g.name()).collect();
        writeln!(
            f,
            "\nprofile {}; {}; compared under the guarantees: {}",
            implemented_profile(),
            self.target,
            if guarantees.is_empty() {
                "none (outcomes only)".to_string()
            } else {
                guarantees.join(", ")
            }
        )?;
        write!(
            f,
            "{} passed, {} failed, {} skipped, {} malformed",
            self.passed(),
            self.failed(),
            self.skipped(),
            self.malformed.len()
        )
    }
}

impl Corpus {
    /// Finds every case and result under a directory, and checks the corpus.
    ///
    /// # Errors
    ///
    /// An I/O error when the directory can't be walked or a file can't be read.
    pub fn load(dir: &Path) -> io::Result<Corpus> {
        let mut files = Vec::new();
        walk(dir, &mut files)?;
        files.sort();
        let mut cases: BTreeSet<PathBuf> = BTreeSet::new();
        let mut results: Vec<ResultFile> = Vec::new();
        for f in files {
            let name = f
                .file_name()
                .and_then(|n| n.to_str())
                .unwrap_or_default()
                .to_string();
            if let Some(stem) = name.strip_suffix(".result.yaml") {
                let (case, label) = stem.rsplit_once('.').unwrap_or((stem, ""));
                results.push(ResultFile {
                    case: f.with_file_name(format!("{case}.yaml")),
                    label: label.to_string(),
                    path: f,
                });
            } else if name.ends_with(".read.yaml") || name.ends_with(".resolve.yaml") {
                // A case's stage files: compared only under `stages`, which
                // this runner doesn't make.
            } else if name.ends_with(".yaml") {
                cases.insert(f);
            }
        }
        let mut corpus = Corpus::default();
        let with_results: BTreeSet<&PathBuf> = results.iter().map(|r| &r.case).collect();
        for c in &cases {
            if !with_results.contains(c) {
                corpus.malformed.push(Malformed::NoResult(c.clone()));
            }
        }
        for r in results {
            if !cases.contains(&r.case) {
                corpus.malformed.push(Malformed::NoCase(r.path.clone()));
                continue;
            }
            let text = fs::read_to_string(&r.path)?;
            let doc = match yaml::read(&text) {
                Ok(node) => Doc::from_yaml(&node),
                Err(e) => {
                    corpus
                        .malformed
                        .push(Malformed::Unreadable(r.path.clone(), e.to_string()));
                    continue;
                }
            };
            let Some(profile) = doc.get("profile").and_then(profile_of) else {
                corpus.malformed.push(Malformed::Unreadable(
                    r.path.clone(),
                    "no profile, or one not well formed".into(),
                ));
                continue;
            };
            if profile.label() != r.label {
                corpus.malformed.push(Malformed::Label(
                    r.path.clone(),
                    r.label.clone(),
                    profile.label(),
                ));
                continue;
            }
            corpus.results.push((r, doc, profile));
        }
        Ok(corpus)
    }

    /// Runs every result at its own profile, under the default target config:
    /// the reference strategy alone.
    ///
    /// # Errors
    ///
    /// An I/O error when a case can't be read.
    pub fn run(&self) -> io::Result<Report> {
        self.run_under(&TargetConfig::default())
    }

    /// Runs every result at its own profile, under a target config.
    ///
    /// # Errors
    ///
    /// An I/O error when a case can't be read.
    pub fn run_under(
        &self,
        target: &TargetConfig,
    ) -> io::Result<Report> {
        let mine = implemented_profile();
        let guarantees = guarantees();
        let mut report = Report {
            target: target.clone(),
            malformed: self.malformed.clone(),
            ..Report::default()
        };
        for (r, expected, profile) in &self.results {
            if !profile.within(&mine) {
                let why =
                    format!("profile {profile} is beyond this implementation's profile {mine}");
                report
                    .verdicts
                    .push((r.path.clone(), Verdict::Skipped(why)));
                continue;
            }
            let text = fs::read_to_string(&r.case)?;
            let verdict = match try_run_case_under(&text, profile, target) {
                Ok(actual) => {
                    let diffs = compare(
                        &expected.without_skipped(&guarantees),
                        &actual.without_skipped(&guarantees),
                    );
                    if diffs.is_empty() {
                        Verdict::Passed
                    } else {
                        Verdict::Failed(diffs)
                    }
                }
                Err(e) => Verdict::Skipped(e.to_string()),
            };
            report.verdicts.push((r.path.clone(), verdict));
        }
        Ok(report)
    }
}

/// A result's `profile`: `{level, extensions}`, the extensions in the spec's
/// order.
fn profile_of(d: &Doc) -> Option<Profile> {
    let level = Level::parse(d.get("level")?.as_str()?)?;
    let Doc::List(items) = d.get("extensions")? else {
        return None;
    };
    let extensions: Option<Vec<Extension>> = items
        .iter()
        .map(|e| Extension::parse(e.as_str()?))
        .collect();
    let extensions = extensions?;
    if extensions.windows(2).any(|w| w[0] >= w[1]) {
        return None;
    }
    Some(Profile::new(level, extensions))
}

fn walk(
    dir: &Path,
    out: &mut Vec<PathBuf>,
) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            walk(&path, out)?;
        } else if path.extension().is_some_and(|e| e == "yaml") {
            out.push(path);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scratch(name: &str) -> PathBuf {
        let dir =
            std::env::temp_dir().join(format!("caliper-corpus-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn a_malformed_corpus_is_reported() {
        let dir = scratch("malformed");
        fs::write(
            dir.join("lonely.yaml"),
            "contract: {for_some: {}, yields: {y: [1]}}",
        )
        .unwrap();
        fs::write(
            dir.join("orphan.L0.result.yaml"),
            "profile: {level: L0, extensions: []}",
        )
        .unwrap();
        fs::write(
            dir.join("c.yaml"),
            "contract: {for_some: {}, yields: {y: [1]}}",
        )
        .unwrap();
        fs::write(
            dir.join("c.L1.result.yaml"),
            "profile: {level: L0, extensions: []}",
        )
        .unwrap();
        let corpus = Corpus::load(&dir).unwrap();
        let mut kinds: Vec<&str> = corpus
            .malformed
            .iter()
            .map(|m| match m {
                Malformed::NoCase(_) => "no case",
                Malformed::NoResult(_) => "no result",
                Malformed::Unreadable(..) => "unreadable",
                Malformed::Label(..) => "label",
            })
            .collect();
        kinds.sort();
        assert_eq!(kinds, ["label", "no case", "no result"]);
        assert!(!corpus.run().unwrap().ok());
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn results_beyond_the_profile_are_skipped() {
        let dir = scratch("skip");
        fs::write(
            dir.join("c.yaml"),
            "contract: {for_some: {}, yields: {y: [1]}}",
        )
        .unwrap();
        fs::write(
            dir.join("c.L5-monomial.result.yaml"),
            "profile: {level: L5, extensions: [monomial]}",
        )
        .unwrap();
        fs::write(
            dir.join("c.L0.result.yaml"),
            "profile: {level: L0, extensions: []}\noutcome: valid\nsignature: {params: {}, rules: [], requires: []}\n\
             determination: {outcome: solvable}\ntemplate: {implied: [], determinacy: [], call: []}\n",
        )
        .unwrap();
        let report = Corpus::load(&dir).unwrap().run().unwrap();
        assert_eq!(
            (report.passed(), report.failed(), report.skipped()),
            (1, 0, 1)
        );
        assert!(report.ok());
        fs::remove_dir_all(&dir).unwrap();
    }
}
