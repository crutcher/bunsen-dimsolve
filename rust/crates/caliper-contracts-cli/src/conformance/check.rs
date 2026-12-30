//! Checking the corpus: each case's results, run and compared with its files
//! (`spec/format.md`, Checking the corpus).
//!
//! [`check`] runs every selected case of a [`Corpus`] at each profile it is
//! pinned at, under a target config, compares what this implementation gives
//! with the result assembled from the case's files, under the implementation's
//! guarantees, and gives a [`Report`]: each difference as a [`Finding`], with
//! its kind and its place, each case's [`CaseState`], and each pinned profile
//! skipped as beyond this implementation's, with the reason.
//!
//! It also proves each selected valid case's level as far as this
//! implementation's profile reaches (`spec/format.md`, A case's level): a
//! level within the profile is pinned, and the case is `beyond_profile` at
//! each profile immediately below it; a level that is `never`, or beyond the
//! profile, is checked instead at the profile itself, where the case must not
//! be `solvable`, and counted as checked, not proven.
//!
//! This implementation doesn't guarantee `stages`, so each result is run from
//! the case document alone, and the stage files are not compared.

use std::{
    collections::BTreeSet,
    fmt,
};

use caliper_contracts::{
    case::Case,
    determine::{
        Unsupported,
        implemented_profile,
    },
    doc::{
        Difference,
        Doc,
        Step,
        differences,
        path_text,
    },
    problem::Problems,
    process::ProcessTemplate,
    profile::{
        Guarantee,
        Profile,
    },
    read::{
        read_case_node,
        unreadable,
    },
    resolve::resolve_case,
    result::{
        guarantees,
        try_run_read_under,
    },
    strategy::TargetConfig,
};

use super::{
    corpus::{
        CaseFiles,
        CaseFolder,
        CaseLevel,
        Compiled,
        Corpus,
        Entry,
        Group,
        Pin,
        TestFile,
        profile_doc,
    },
    finding::{
        Finding,
        Kind,
    },
    select::{
        Part,
        Selector,
    },
};

/// What a check covers, and how it runs.
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// The target config each case is compiled under.
    pub target: TargetConfig,
    /// The cases and parts to check; every case, whole, when empty.
    pub selectors: Vec<Selector>,
    /// The kinds of difference to report; every kind when empty.
    pub only: BTreeSet<Kind>,
}

/// How a case came out.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CaseState {
    /// Every result compared agrees.
    Passed,
    /// Some result differs.
    Differ,
    /// The case's folder breaks the form, and is not compared.
    Malformed,
    /// No result was compared: every pinned profile selected was skipped, or
    /// the selectors name no part this implementation compares.
    Skipped,
}

/// A pinned profile skipped, with the reason.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Skip {
    /// The case's id.
    pub case: String,
    /// The profile's label.
    pub profile: String,
    /// Why it was skipped.
    pub reason: String,
}

/// A check's report.
#[derive(Clone, Debug)]
pub struct Report {
    /// The target config the cases were compiled under.
    pub target: TargetConfig,
    /// The kinds reported; every kind when empty.
    pub only: BTreeSet<Kind>,
    /// The differences reported, grouped by case, in the corpus's order.
    pub findings: Vec<Finding>,
    /// Each case checked, with its state, in the corpus's order.
    pub cases: Vec<(String, CaseState)>,
    /// The groups checked that break the form: their `index.yaml`, their
    /// names, or their entries' places in the tree.
    pub groups_malformed: usize,
    /// The pinned profiles skipped.
    pub skipped: Vec<Skip>,
    /// The cases whose level was checked at this implementation's profile,
    /// not proven: a level that is `never`, or beyond the profile.
    pub levels_checked: usize,
}

impl Report {
    fn cases_in(
        &self,
        state: CaseState,
    ) -> usize {
        self.cases.iter().filter(|(_, s)| *s == state).count()
    }

    /// The number of cases passed.
    pub fn passed(&self) -> usize {
        self.cases_in(CaseState::Passed)
    }

    /// The number of cases that differ.
    pub fn differ(&self) -> usize {
        self.cases_in(CaseState::Differ)
    }

    /// The number of cases whose folder breaks the form.
    pub fn malformed(&self) -> usize {
        self.cases_in(CaseState::Malformed)
    }

    /// The number of cases none of whose results was compared.
    pub fn skipped_cases(&self) -> usize {
        self.cases_in(CaseState::Skipped)
    }

    /// The number of differences reported of a kind.
    pub fn count(
        &self,
        kind: Kind,
    ) -> usize {
        self.findings.iter().filter(|f| f.kind == kind).count()
    }

    /// Whether the check passed: no difference reported, and the corpus well
    /// formed.
    pub fn ok(&self) -> bool {
        self.findings.is_empty() && self.malformed() == 0 && self.groups_malformed == 0
    }

    /// The header: the profile, the guarantees compared under, and the target
    /// config.
    fn header(&self) -> Vec<String> {
        let names: Vec<&str> = guarantees().iter().map(|g: &Guarantee| g.name()).collect();
        vec![
            format!("profile: {}", implemented_profile()),
            format!(
                "guarantees: {}",
                if names.is_empty() {
                    "none (outcomes only)".to_string()
                } else {
                    names.join(", ")
                }
            ),
            self.target.to_string(),
        ]
    }

    /// The counts, on two lines: the cases, the groups malformed, the
    /// profiles skipped and the levels checked, not proven; then the
    /// differences, by kind.
    fn counts(&self) -> Vec<String> {
        let kinds: Vec<String> = Kind::ALL
            .iter()
            .map(|k| format!("{k} {}", self.count(*k)))
            .collect();
        vec![
            format!(
                "{} cases: {} passed, {} differ, {} malformed, {} skipped; {} groups \
                 malformed; {} profiles skipped; {} levels checked, not proven (up to {})",
                self.cases.len(),
                self.passed(),
                self.differ(),
                self.malformed(),
                self.skipped_cases(),
                self.groups_malformed,
                self.skipped.len(),
                self.levels_checked,
                implemented_profile()
            ),
            format!("differences: {}", kinds.join(", ")),
        ]
    }

    /// The report for an agent: a YAML list of the differences, each
    /// `{case, test, kind, file, at: {profile, path}, expected, got}`, with
    /// the header, the skips and the counts as comments.
    pub fn to_yaml(&self) -> String {
        let mut out = String::new();
        for line in self.header() {
            out.push_str(&format!("# {line}\n"));
        }
        out.push_str(&Doc::List(self.findings.iter().map(Finding::to_doc).collect()).to_yaml());
        for skip in &self.skipped {
            out.push_str(&format!(
                "# skipped {} at {}: {}\n",
                skip.case, skip.profile, skip.reason
            ));
        }
        for line in self.counts() {
            out.push_str(&format!("# {line}\n"));
        }
        out
    }
}

impl fmt::Display for Report {
    /// Each difference, grouped by case, then by kind; each profile skipped,
    /// with the reason; then the counts.
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        for line in self.header() {
            writeln!(f, "{line}")?;
        }
        let mut i = 0;
        while i < self.findings.len() {
            let case = &self.findings[i].case;
            let end = self.findings[i..]
                .iter()
                .position(|x| x.case != *case)
                .map_or(self.findings.len(), |n| i + n);
            writeln!(f, "{case}")?;
            for kind in Kind::ALL {
                let mut of_kind = self.findings[i..end].iter().filter(|x| x.kind == kind);
                if let Some(first) = of_kind.next() {
                    writeln!(f, "  {kind}")?;
                    writeln!(f, "    {first}")?;
                    for x in of_kind {
                        writeln!(f, "    {x}")?;
                    }
                }
            }
            i = end;
        }
        for skip in &self.skipped {
            writeln!(
                f,
                "skipped {} at {}: {}",
                skip.case, skip.profile, skip.reason
            )?;
        }
        let counts = self.counts();
        write!(f, "{}\n{}", counts[0], counts[1])
    }
}

/// Checks the corpus: each selected case at each profile it is pinned at.
///
/// # Errors
///
/// A message when a selector matches no case.
///
/// ```
/// use caliper_contracts_cli::conformance::{
///     Corpus,
///     Kind,
///     Options,
///     Selector,
///     check,
/// };
///
/// let root = std::env::temp_dir().join(format!("caliper-check-doc-{}", std::process::id()));
/// let problems = "outcome: invalid\nproblems: [{at: for_some.b, code: wrong_kind}]\n";
/// for (path, text) in [
///     ("index.yaml", "title: The corpus\nentries: [t]\n"),
///     ("t/index.yaml", "title: A group\nentries: [bad]\n"),
///     (
///         "t/bad/contract.yaml",
///         "name: bad\nlabel: A wrong kind\ndescription: x\nfor_some: {b: [int]}\naccepts: {x: [b]}\n",
///     ),
///     ("t/bad/normalized.yaml", problems),
///     ("t/bad/compiled.yaml", problems),
/// ] {
///     std::fs::create_dir_all(root.join(path).parent().unwrap()).unwrap();
///     std::fs::write(root.join(path), text).unwrap();
/// }
/// let corpus = Corpus::load(&root).unwrap();
/// let report = check(&corpus, &Options::default()).unwrap();
/// assert!(report.ok());
/// assert_eq!(report.passed(), 1);
///
/// std::fs::write(
///     root.join("t/bad/compiled.yaml"),
///     problems.replace("wrong_kind", "syntax"),
/// )
/// .unwrap();
/// let corpus = Corpus::load(&root).unwrap();
/// let options = Options {
///     selectors: vec![Selector::try_parse("t/*").unwrap()],
///     ..Options::default()
/// };
/// let report = check(&corpus, &options).unwrap();
/// assert_eq!(report.count(Kind::Report), 1);
/// assert_eq!(
///     report.findings[0].path.as_deref(),
///     Some("problems[0].code")
/// );
/// std::fs::remove_dir_all(&root).unwrap();
/// ```
pub fn check(
    corpus: &Corpus,
    options: &Options,
) -> Result<Report, String> {
    for s in &options.selectors {
        if !corpus.cases().any(|c| s.cases.matches(&c.id)) {
            return Err(format!("the selector `{}` matches no case", s.cases));
        }
    }
    let mut report = Report {
        target: options.target.clone(),
        only: options.only.clone(),
        findings: Vec::new(),
        cases: Vec::new(),
        groups_malformed: 0,
        skipped: Vec::new(),
        levels_checked: 0,
    };
    check_group(&corpus.group, options, &mut report);
    Ok(report)
}

/// Whether a difference is of a kind the options report.
fn reported(
    options: &Options,
    f: &Finding,
) -> bool {
    options.only.is_empty() || options.only.contains(&f.kind)
}

/// The parts of a case the selectors name: none, for the whole case, when
/// there are no selectors; `None` when they don't select it.
fn selected<'o>(
    options: &'o Options,
    id: &str,
) -> Option<Vec<&'o Part>> {
    let parts: Vec<&Part> = options
        .selectors
        .iter()
        .filter(|s| s.cases.matches(id))
        .map(|s| &s.part)
        .collect();
    (options.selectors.is_empty() || !parts.is_empty()).then_some(parts)
}

/// Checks a group: its own form, where a case in it is selected, then each
/// entry in its order.
fn check_group(
    group: &Group,
    options: &Options,
    report: &mut Report,
) {
    if options.selectors.is_empty()
        || group
            .cases()
            .iter()
            .any(|c| selected(options, &c.id).is_some())
    {
        if !group.index.is_empty() {
            report.groups_malformed += 1;
        }
        report
            .findings
            .extend(group.index.iter().filter(|f| reported(options, f)).cloned());
    }
    for entry in &group.entries {
        match entry {
            Entry::Group(g) => check_group(g, options, report),
            Entry::Case(case) => {
                if let Some(parts) = selected(options, &case.id) {
                    check_folder(case, parts, options, report);
                }
            }
        }
    }
}

/// Checks a selected case's folder: its form, then, where it keeps it, the
/// parts selected.
fn check_folder(
    case: &CaseFolder,
    parts: Vec<&Part>,
    options: &Options,
    report: &mut Report,
) {
    let parts = if parts.is_empty() {
        vec![&Part::All]
    } else {
        parts
    };
    let state = match &case.files {
        Err(findings) => {
            report
                .findings
                .extend(findings.iter().filter(|f| reported(options, f)).cloned());
            CaseState::Malformed
        }
        Ok(files) => {
            let (compared, mut findings) = check_case(
                &case.id,
                files,
                &parts,
                &options.target,
                &mut report.skipped,
            );
            if parts
                .iter()
                .any(|p| matches!(p, Part::All | Part::Compiled(_)))
            {
                let (checked, level) = prove_level(&case.id, files, &options.target);
                report.levels_checked += usize::from(checked);
                findings.extend(level);
            }
            let findings: Vec<Finding> = findings
                .into_iter()
                .filter(|f| reported(options, f) && parts.iter().any(|p| covers(p, f)))
                .collect();
            let state = if !findings.is_empty() {
                CaseState::Differ
            } else if compared {
                CaseState::Passed
            } else {
                CaseState::Skipped
            };
            report.findings.extend(findings);
            state
        }
    };
    report.cases.push((case.id.clone(), state));
}

/// Whether a part covers a difference.
fn covers(
    part: &Part,
    f: &Finding,
) -> bool {
    match part {
        Part::All => true,
        Part::Normalized => f.kind == Kind::Normalized,
        Part::Resolved => f.kind == Kind::Resolved,
        Part::Compiled(None) => f.file == "compiled.yaml",
        Part::Compiled(Some(label)) => {
            f.file == "compiled.yaml"
                && (!f
                    .path
                    .as_deref()
                    .is_some_and(|p| p.starts_with("profiles."))
                    || f.profile.as_deref() == Some(label))
        }
        Part::Tests(glob) => f
            .test
            .as_deref()
            .is_some_and(|t| glob.as_ref().is_none_or(|g| g.matches(t))),
    }
}

/// Whether the parts name a result at a pinned profile, by its label; `None`
/// for an invalid case's one result, or a valid case's shared part.
fn runs_result(
    parts: &[&Part],
    label: Option<&str>,
) -> bool {
    parts.iter().any(|p| match p {
        Part::All | Part::Compiled(None) | Part::Tests(_) => true,
        Part::Compiled(Some(l)) => label.is_none_or(|label| label == l),
        Part::Normalized | Part::Resolved => false,
    })
}

/// Runs one case's results, and compares each. Gives whether any was
/// compared, and the differences.
fn check_case(
    id: &str,
    files: &CaseFiles,
    parts: &[&Part],
    target: &TargetConfig,
    skipped: &mut Vec<Skip>,
) -> (bool, Vec<Finding>) {
    let mine = implemented_profile();
    let guarantees = guarantees();
    let read = match files.case_document() {
        Some(node) => read_case_node(&node),
        None => Err(unreadable()),
    };
    let mut expected = files.expected(&mine);
    // A valid case pinned at no profile: what its results share, at this
    // implementation's profile.
    let shared_only = matches!(&files.compiled, Compiled::Valid { pins, .. } if pins.is_empty());
    if let Compiled::Valid { signature, .. } = &files.compiled
        && shared_only
    {
        expected.push((
            None,
            Doc::map([
                ("profile", profile_doc(&mine)),
                ("outcome", Doc::str("valid")),
                ("signature", signature.clone()),
            ]),
        ));
    }
    let mut compared = false;
    let mut shared_done = false;
    let mut findings = Vec::new();
    for (pin, want) in expected {
        let label = pin.map(|p| p.label.as_str());
        if !runs_result(parts, label) {
            continue;
        }
        let profile = pin.map_or_else(|| mine.clone(), |p| p.profile.clone());
        if !profile.within(&mine) {
            skipped.push(Skip {
                case: id.to_string(),
                profile: profile.label(),
                reason: format!("profile {profile} is beyond this implementation's profile {mine}"),
            });
            continue;
        }
        let got = match try_run_read_under(read.clone(), &profile, target) {
            Ok(got) => got,
            Err(e) => {
                skipped.push(Skip {
                    case: id.to_string(),
                    profile: profile.label(),
                    reason: e.to_string(),
                });
                continue;
            }
        };
        let got = if shared_only {
            keep_keys(&got, &["profile", "outcome", "signature"])
        } else {
            got
        };
        compared = true;
        let cmp = Comparison {
            id,
            files,
            pin,
            profile: &profile,
            skip_shared: shared_done,
        };
        findings.extend(cmp.compare(
            &want.without_skipped(&guarantees),
            &got.without_skipped(&guarantees),
        ));
        shared_done = true;
    }
    (compared, findings)
}

/// Proves a valid case's level as far as this implementation's profile
/// reaches (`spec/format.md`, A case's level). A level within the profile
/// must be pinned, and the case is determined at each profile immediately
/// below it, where it must be `beyond_profile`; its determination at the
/// level is a pin's, compared with the pin's results. A level that is
/// `never`, or beyond the profile, is checked at the profile itself, where the
/// case must not be `solvable`. Gives whether the level was checked rather
/// than proven, and the differences, kind `level`.
fn prove_level(
    id: &str,
    files: &CaseFiles,
    target: &TargetConfig,
) -> (bool, Vec<Finding>) {
    let Compiled::Valid { level, pins, .. } = &files.compiled else {
        return (false, Vec::new());
    };
    let mine = implemented_profile();
    let read = match files.case_document() {
        Some(node) => read_case_node(&node),
        None => Err(unreadable()),
    };
    let outcome_at = |profile: &Profile| match determination_at(&read, profile, target) {
        Ok(Some(outcome)) => outcome.to_string(),
        Ok(None) => "invalid, with no determination".to_string(),
        Err(e) => e.to_string(),
    };
    let mut findings = Vec::new();
    match level {
        CaseLevel::At(at) if at.within(&mine) => {
            if !pins.iter().any(|p| p.profile == *at) {
                findings.push(Finding::level(
                    id,
                    &at.label(),
                    format!("a pin at the level, within this implementation's profile {mine}"),
                    "none",
                ));
            }
            for below in at.immediately_below() {
                let got = outcome_at(&below);
                if got != "beyond_profile" {
                    findings.push(Finding::level(id, &below.label(), "beyond_profile", got));
                }
            }
            (false, findings)
        }
        _ => {
            let got = outcome_at(&mine);
            if got == "solvable" {
                findings.push(Finding::level(
                    id,
                    &mine.label(),
                    format!("not solvable, the level being {}", level.label()),
                    got,
                ));
            }
            (true, findings)
        }
    }
}

/// The case's determination's outcome at a profile: its name, or `None` where
/// the case is invalid.
///
/// # Errors
///
/// [`Unsupported`] where the profile is beyond this implementation's.
fn determination_at(
    read: &Result<Case, Problems>,
    profile: &Profile,
    target: &TargetConfig,
) -> Result<Option<&'static str>, Unsupported> {
    let Ok(case) = read else {
        return Ok(None);
    };
    let Ok(resolved) = resolve_case(case) else {
        return Ok(None);
    };
    let template = ProcessTemplate::try_compile(
        case.contract.clone(),
        resolved.system,
        profile,
        target.clone(),
    )?;
    Ok(Some(template.determination().outcome_name()))
}

/// A map with only the keys named.
fn keep_keys(
    d: &Doc,
    keys: &[&str],
) -> Doc {
    match d {
        Doc::Map(entries) => Doc::Map(
            entries
                .iter()
                .filter(|(k, _)| keys.contains(&k.as_str()))
                .cloned()
                .collect(),
        ),
        other => other.clone(),
    }
}

/// The keys of a result that `compiled.yaml` holds once, for every profile.
const SHARED: [&str; 3] = ["outcome", "problems", "signature"];

/// One result's comparison, with what places each difference in its file.
struct Comparison<'a> {
    id: &'a str,
    files: &'a CaseFiles,
    pin: Option<&'a Pin>,
    profile: &'a Profile,
    /// Whether the shared parts were compared at an earlier profile.
    skip_shared: bool,
}

impl Comparison<'_> {
    /// Compares an expected result with the one given, each with what is not
    /// compared left out.
    fn compare(
        &self,
        want: &Doc,
        got: &Doc,
    ) -> Vec<Finding> {
        let mut keys: Vec<&str> = Vec::new();
        for d in [want, got] {
            if let Doc::Map(entries) = d {
                for (k, _) in entries {
                    if !keys.contains(&k.as_str()) {
                        keys.push(k);
                    }
                }
            }
        }
        let mut findings = Vec::new();
        for key in keys {
            if key == "profile" || (self.skip_shared && SHARED.contains(&key)) {
                continue;
            }
            if key == "invocations" {
                findings.extend(self.invocations(want.get(key), got.get(key)));
                continue;
            }
            for d in diff(want.get(key), got.get(key)) {
                let mut path = vec![Step::Key(key.to_string())];
                path.extend(d.path);
                findings.push(self.compiled(path, d.expected, d.got));
            }
        }
        findings
    }

    /// A difference in `compiled.yaml`, at a path into the result.
    fn compiled(
        &self,
        path: Vec<Step>,
        expected: Option<Doc>,
        got: Option<Doc>,
    ) -> Finding {
        let kind = if is_report(&path) {
            Kind::Report
        } else {
            Kind::Compiled
        };
        let shared = matches!(path.first(), Some(Step::Key(k)) if SHARED.contains(&k.as_str()));
        let place = match self.pin {
            Some(pin) if !shared => format!("profiles.{}.{}", pin.label, path_text(&path)),
            _ => path_text(&path),
        };
        Finding {
            case: self.id.to_string(),
            test: None,
            kind,
            file: "compiled.yaml".into(),
            profile: Some(self.profile.label()),
            path: Some(place),
            expected,
            got,
        }
    }

    /// The tests' outcomes, each compared with its claim.
    fn invocations(
        &self,
        want: Option<&Doc>,
        got: Option<&Doc>,
    ) -> Vec<Finding> {
        let mut findings = Vec::new();
        for t in &self.files.tests {
            let w = want.and_then(|d| d.get(&t.name));
            let g = got.and_then(|d| d.get(&t.name));
            for d in diff(w, g) {
                findings.push(self.test(t, d));
            }
        }
        findings
    }

    /// A difference in a test's outcome, placed in its file: under `except`
    /// for this profile where the test has it, else under `expect`.
    fn test(
        &self,
        t: &TestFile,
        d: Difference,
    ) -> Finding {
        let runs = self.pin.is_some_and(|p| p.runs(t));
        let base = match self.pin {
            Some(pin) if runs && t.except.iter().any(|(l, _)| *l == pin.label) => {
                Some(format!("except.{}", pin.label))
            }
            _ if runs => Some("expect".to_string()),
            _ => None,
        };
        let rest = path_text(&d.path);
        let place = match (base, rest.is_empty()) {
            (Some(b), true) => Some(b),
            (Some(b), false) => Some(format!("{b}.{rest}")),
            (None, true) => None,
            (None, false) => Some(rest),
        };
        let report = matches!(
            d.path.first(),
            Some(Step::Key(k)) if matches!(k.as_str(), "failures" | "forced" | "inadmissible")
        );
        Finding {
            case: self.id.to_string(),
            test: Some(t.name.clone()),
            kind: if report { Kind::Report } else { Kind::Outcome },
            file: format!("tests/{}.yaml", t.name),
            profile: Some(self.profile.label()),
            path: place,
            expected: d.expected,
            got: d.got,
        }
    }
}

/// The differences between what each side holds, either perhaps absent.
fn diff(
    want: Option<&Doc>,
    got: Option<&Doc>,
) -> Vec<Difference> {
    match (want, got) {
        (Some(w), Some(g)) => differences(w, g),
        (None, None) => vec![],
        (w, g) => vec![Difference {
            path: vec![],
            expected: w.cloned(),
            got: g.cloned(),
        }],
    }
}

/// Whether a path into a result is in a report (`spec/format.md`, Checking
/// the corpus): a case's `problems`; an `undetermined` determination's
/// `free`; an instance's `problems`, `free`, or a refusal's `check`, `at` and
/// `value`.
fn is_report(path: &[Step]) -> bool {
    let key = |i: usize| match path.get(i) {
        Some(Step::Key(k)) => Some(k.as_str()),
        _ => None,
    };
    match key(0) {
        Some("problems") => true,
        Some("determination") => key(1) == Some("free"),
        Some("instances") => matches!(key(2), Some("problems" | "free" | "check" | "at" | "value")),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::conformance::testing::{
        Scratch,
        edit,
        one_case,
        replace,
        tiny,
    };

    fn run(
        files: &[(String, String)],
        options: &Options,
    ) -> Report {
        let s = Scratch::with(files);
        let corpus = Corpus::load(s.path()).unwrap();
        check(&corpus, options).unwrap()
    }

    fn lines(report: &Report) -> Vec<String> {
        report
            .findings
            .iter()
            .map(|f| format!("{} {}", f.kind, f))
            .collect()
    }

    #[test]
    fn the_tiny_corpus_passes() {
        let report = run(&tiny(), &Options::default());
        assert!(report.ok(), "{report}");
        assert_eq!(report.passed(), 1);
        let text = report.to_string();
        assert!(
            text.contains("1 cases: 1 passed, 0 differ, 0 malformed"),
            "{text}"
        );
    }

    #[test]
    fn each_difference_has_its_kind_and_its_place() {
        let files = replace(
            tiny(),
            "t/tiny/compiled.yaml",
            "membership: {domain: int, ge: 1}}]",
            "membership: {domain: int, ge: 2}}]",
        );
        let files = replace(files, "t/tiny/compiled.yaml", "value: 0}", "value: 1}");
        let files = replace(files, "t/tiny/tests/fits.yaml", "{b: 3}", "{b: 4}");
        let files = replace(
            files,
            "t/tiny/tests/low.yaml",
            "check: membership",
            "check: rule",
        );
        let report = run(&files, &Options::default());
        assert!(!report.ok());
        assert_eq!(report.differ(), 1);
        assert_eq!(
            lines(&report),
            [
                "compiled compiled.yaml: profiles.L0.template.call[0].membership.ge (at L0): \
                 expected 2, got 1",
                "report compiled.yaml: profiles.L0.instances.zero.value (at L0): expected 1, got 0",
                "outcome tests/fits.yaml: expect.witness.b (at L0): expected 4, got 3",
                "report tests/low.yaml: expect.failures[0].check (at L0): expected rule, got \
                 membership",
            ]
        );
        assert_eq!(
            (
                report.count(Kind::Compiled),
                report.count(Kind::Outcome),
                report.count(Kind::Report)
            ),
            (1, 1, 2)
        );
        let fits = &report.findings[2];
        assert_eq!(fits.test.as_deref(), Some("fits"));
        assert!(report.to_yaml().contains("path: expect.witness.b"));

        let only = Options {
            only: [Kind::Outcome].into(),
            ..Options::default()
        };
        let report = run(&files, &only);
        assert_eq!(report.findings.len(), 1);
        assert_eq!(report.count(Kind::Outcome), 1);
    }

    #[test]
    fn an_except_entry_is_the_claim_at_its_profile() {
        let files = replace(
            tiny(),
            "t/tiny/tests/fits.yaml",
            "given: {x: [3]}\n",
            "given: {x: [3]}\nexcept: {L0: {outcome: accepted, witness: {b: 5}, shapes: {x: [3], \"y\": [6]}}}\n",
        );
        let report = run(&files, &Options::default());
        assert_eq!(
            lines(&report),
            ["outcome tests/fits.yaml: except.L0.witness.b (at L0): expected 5, got 3"]
        );
    }

    #[test]
    fn a_malformed_case_is_not_compared() {
        let files = replace(tiny(), "t/tiny/tests/fits.yaml", "{b: 3}", "{b: 4}");
        let files = replace(files, "t/tiny/contract.yaml", "name: tiny", "name: tin");
        let report = run(&files, &Options::default());
        assert_eq!(report.malformed(), 1);
        assert_eq!(
            lines(&report),
            ["index contract.yaml: name: expected tiny, got tin"]
        );
        assert!(!report.ok());
        // A group's index is counted apart from its cases.
        let report = run(&edit(tiny(), "t/index.yaml", None), &Options::default());
        assert_eq!((report.passed(), report.groups_malformed), (1, 1));
        assert!(!report.ok());
    }

    #[test]
    fn a_profile_beyond_the_implementations_is_skipped() {
        let compiled = tiny()
            .into_iter()
            .find(|(p, _)| p == "t/tiny/compiled.yaml")
            .unwrap()
            .1;
        // A pin above L0, whose result changes from L0's.
        let entry = compiled.split_once("profiles:\n").unwrap().1;
        let entry = entry
            .replace("  L0:", "  L5-monomial:")
            .replace("round: 0", "round: 1");
        let files = edit(
            tiny(),
            "t/tiny/compiled.yaml",
            Some(&format!("{compiled}{entry}")),
        );
        let report = run(&files, &Options::default());
        assert!(report.ok(), "{report}");
        assert_eq!(report.skipped.len(), 1);
        assert_eq!(report.skipped[0].profile, "L5-monomial");
        assert!(
            report
                .to_string()
                .contains("skipped t/tiny at L5-monomial: profile L5-monomial is beyond")
        );

        // Pinned only beyond the profile, at a level beyond it too, the
        // tests are skipped, not passed; the level, checked at this
        // implementation's profile, solves the case there.
        let files = replace(files, "t/tiny/compiled.yaml", "  L0:", "  L4-monomial:");
        let files = replace(
            files,
            "t/tiny/compiled.yaml",
            "level: L0",
            "level: L4-monomial",
        );
        let tests = Options {
            selectors: vec![Selector::try_parse("t/tiny:tests").unwrap()],
            ..Options::default()
        };
        let report = run(&files, &tests);
        assert_eq!((report.passed(), report.skipped_cases()), (0, 1));
        assert_eq!((report.skipped.len(), report.levels_checked), (2, 0));
        let report = run(&files, &Options::default());
        assert_eq!((report.skipped_cases(), report.differ()), (0, 1));
        assert_eq!(report.levels_checked, 1);
        assert_eq!(
            lines(&report),
            [format!(
                "level compiled.yaml: level (at {mine}): expected not solvable, the level \
                 being L4-monomial, got solvable",
                mine = implemented_profile()
            )]
        );
    }

    #[test]
    fn an_invalid_case_is_compared_at_the_implementations_profile() {
        let files: Vec<_> = tiny()
            .into_iter()
            .filter(|(p, _)| !p.contains("/tests/") && !p.ends_with("resolved.yaml"))
            .collect();
        let files = replace(
            files,
            "t/tiny/contract.yaml",
            "for_some: {b: {domain: int, ge: 1}}",
            "for_some: {b: [int]}",
        );
        let files = edit(
            files,
            "t/tiny/normalized.yaml",
            Some("outcome: invalid\nproblems: [{at: for_some.b, code: wrong_kind}]\n"),
        );
        let invalid = "outcome: invalid\nproblems: [{at: for_some.b, code: wrong_kind}]\n";
        let report = run(
            &edit(files.clone(), "t/tiny/compiled.yaml", Some(invalid)),
            &Options::default(),
        );
        assert!(report.ok(), "{report}");
        assert_eq!(report.passed(), 1);
        let report = run(
            &edit(
                files,
                "t/tiny/compiled.yaml",
                Some(&invalid.replace("wrong_kind", "syntax")),
            ),
            &Options::default(),
        );
        assert_eq!(
            lines(&report),
            [format!(
                "report compiled.yaml: problems[0].code (at {}): expected syntax, got wrong_kind",
                implemented_profile()
            )]
        );
    }

    #[test]
    fn selectors_narrow_the_check() {
        let files = replace(tiny(), "t/tiny/tests/fits.yaml", "{b: 3}", "{b: 4}");
        let files = replace(
            files,
            "t/tiny/compiled.yaml",
            "membership: {domain: int, ge: 1}}]",
            "membership: {domain: int, ge: 2}}]",
        );
        let with = |sels: &[&str]| Options {
            selectors: sels
                .iter()
                .map(|s| Selector::try_parse(s).unwrap())
                .collect(),
            ..Options::default()
        };
        let kinds = |r: &Report| -> Vec<Kind> { r.findings.iter().map(|f| f.kind).collect() };
        let r = run(&files, &with(&["t/*"]));
        assert_eq!(kinds(&r), [Kind::Compiled, Kind::Outcome]);
        let r = run(&files, &with(&["t/tiny:tests/f*"]));
        assert_eq!(kinds(&r), [Kind::Outcome]);
        let r = run(&files, &with(&["t/tiny:tests/low"]));
        assert_eq!((kinds(&r), r.passed()), (vec![], 1));
        let r = run(&files, &with(&["t/tiny:compiled/L0"]));
        assert_eq!(kinds(&r), [Kind::Compiled]);
        let r = run(&files, &with(&["t/tiny:compiled/L1"]));
        assert_eq!((kinds(&r), r.skipped_cases()), (vec![], 1));
        let r = run(&files, &with(&["t/tiny:normalized"]));
        assert_eq!((kinds(&r), r.skipped_cases()), (vec![], 1));
        let s = Scratch::with(&files);
        let corpus = Corpus::load(s.path()).unwrap();
        assert!(check(&corpus, &with(&["u/*"])).is_err());
    }

    /// `known`: `b` from `x[0] = b + 1`, which needs L1, pinned at `pins`,
    /// each `solvable` with one test, `fits`, or, with no test, at L0,
    /// `beyond_profile`.
    fn known(
        level: &str,
        pins: &[&str],
    ) -> Vec<(String, String)> {
        let mut compiled = format!(
            "level: {level}\noutcome: valid\nsignature: {{params: {{}}, rules: [], requires: []}}\n\
             profiles:\n"
        );
        for pin in pins {
            compiled.push_str(&format!(
                "  {pin}:\n    determination: {{outcome: solvable}}\n    \
                 template: {{implied: [], determinacy: [], call: []}}\n"
            ));
        }
        let fits = "name: fits\nlabel: fits\ngiven: {x: [3]}\nresolved: {shapes: {x: [3]}}\n\
                    expect: {outcome: accepted, witness: {b: 2}, shapes: {x: [3]}}\n";
        let tests: &[(&str, &str)] = if pins.is_empty() {
            compiled.push_str(
                "  L0:\n    determination: {outcome: beyond_profile}\n    \
                 template: {implied: [], call: []}\n",
            );
            &[]
        } else {
            &[("fits", fits)]
        };
        one_case(
            "known",
            "for_some: {b: {domain: int, ge: 1}}\naccepts: {x: [[$add, b, 1]]}\n",
            &compiled,
            tests,
        )
    }

    /// `free`: `x[0] = b * c`, which no profile solves, pinned at L0 and L1.
    fn free(level: &str) -> Vec<(String, String)> {
        one_case(
            "free",
            "for_some: {b: {domain: int, ge: 1}, c: {domain: int, ge: 1}}\n\
             accepts: {x: [[$mul, b, c]]}\n",
            &format!(
                "level: {level}\noutcome: valid\nsignature: {{params: {{}}, rules: [], requires: \
                 []}}\nprofiles:\n  L0:\n    determination: {{outcome: beyond_profile}}\n    \
                 template: {{implied: [], call: []}}\n  L1:\n    determination: {{outcome: \
                 undetermined, free: [b, c]}}\n    template: {{implied: [], call: []}}\n"
            ),
            &[],
        )
    }

    #[test]
    fn a_level_is_proven_below_it() {
        // L0 has nothing below it.
        let report = run(&tiny(), &Options::default());
        assert!(report.ok(), "{report}");
        assert_eq!(report.levels_checked, 0);
        // `known` is beyond profile at L0, immediately below L1.
        let report = run(&known("L1", &["L1"]), &Options::default());
        assert!(report.ok(), "{report}");
        assert_eq!((report.passed(), report.levels_checked), (1, 0));
        assert!(
            report
                .to_string()
                .contains("0 levels checked, not proven (up to ")
        );
    }

    #[test]
    fn a_case_solvable_below_its_level_differs() {
        // `known` is solvable at L1, immediately below L2.
        let report = run(&known("L2", &["L2"]), &Options::default());
        assert_eq!(report.differ(), 1);
        assert_eq!(
            lines(&report),
            ["level compiled.yaml: level (at L1): expected beyond_profile, got solvable"]
        );
        assert_eq!(report.count(Kind::Level), 1);
        assert!(report.to_yaml().contains("kind: level"));
        // Proven only where the selectors name what the case shares.
        let with = |sel: &str| Options {
            selectors: vec![Selector::try_parse(sel).unwrap()],
            ..Options::default()
        };
        assert_eq!(
            run(&known("L2", &["L2"]), &with("t/known:compiled/L2")).differ(),
            1
        );
        assert_eq!(
            run(&known("L2", &["L2"]), &with("t/known:tests")).passed(),
            1
        );
        let only = Options {
            only: [Kind::Outcome].into(),
            ..Options::default()
        };
        assert_eq!(run(&known("L2", &["L2"]), &only).passed(), 1);
    }

    #[test]
    fn a_level_within_the_profile_is_pinned() {
        // `known`'s level, L1, is within this implementation's profile, so
        // it must be pinned there; it is pinned at L0 alone.
        let report = run(&known("L1", &[]), &Options::default());
        assert_eq!(
            lines(&report),
            [format!(
                "level compiled.yaml: level (at L1): expected a pin at the level, within this \
                 implementation's profile {}, got none",
                implemented_profile()
            )]
        );
    }

    #[test]
    fn a_level_beyond_the_profile_is_checked_not_proven() {
        for level in ["never", "L5-monomial"] {
            let report = run(&free(level), &Options::default());
            assert!(report.ok(), "{report}");
            assert_eq!(report.levels_checked, 1);
            assert!(
                report.to_string().contains(&format!(
                    "0 profiles skipped; 1 levels checked, not proven (up to {})",
                    implemented_profile()
                )),
                "{report}"
            );
        }
        // `known` is solvable at this implementation's profile.
        let report = run(&known("never", &[]), &Options::default());
        assert_eq!(report.levels_checked, 1);
        assert_eq!(
            lines(&report),
            [format!(
                "level compiled.yaml: level (at {}): expected not solvable, the level being \
                 never, got solvable",
                implemented_profile()
            )]
        );
    }

    #[test]
    fn a_groups_form_is_checked_where_a_case_in_it_is() {
        // Two groups below the corpus's own, `t` and `t/u`, with `t/u`'s
        // index naming nothing, and a second case, `v/tiny`, beside them.
        let mut files: Vec<(String, String)> = tiny()
            .into_iter()
            .map(|(p, t)| match p.strip_prefix("t/tiny/") {
                Some(rest) => (format!("t/u/tiny/{rest}"), t),
                None => (p, t),
            })
            .collect();
        for (p, t) in tiny() {
            if let Some(rest) = p.strip_prefix("t/") {
                files.push((format!("v/{rest}"), t));
            }
        }
        let files = edit(files, "index.yaml", Some("title: T\nentries: [t, v]\n"));
        let files = edit(files, "t/index.yaml", Some("title: T\nentries: [u]\n"));
        let files = edit(files, "t/u/index.yaml", Some("title: U\nentries: []\n"));
        let with = |sels: &[&str]| Options {
            selectors: sels
                .iter()
                .map(|s| Selector::try_parse(s).unwrap())
                .collect(),
            ..Options::default()
        };
        let report = run(&files, &Options::default());
        assert_eq!(
            (report.passed(), report.groups_malformed, lines(&report)),
            (
                2,
                1,
                vec!["index index.yaml: entries: expected tiny named, got not named".to_string()]
            )
        );
        assert_eq!(report.findings[0].case, "t/u");
        assert!(report.to_string().contains("1 groups malformed"));
        let report = run(&files, &with(&["t/u/*"]));
        assert_eq!((report.passed(), report.groups_malformed), (1, 1));
        let report = run(&files, &with(&["v/*"]));
        assert_eq!((report.passed(), report.groups_malformed), (1, 0));
        assert!(report.ok());
    }
}
