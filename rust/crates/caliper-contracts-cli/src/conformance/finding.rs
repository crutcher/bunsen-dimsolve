//! Differences found in the corpus, each with its kind and its place.
//!
//! A [`Finding`] is one difference (`spec/format.md`, Checking the corpus):
//! in the corpus's own form, kind [`Kind::Index`], or between what a file
//! holds and what this implementation gives. It names its case, its test
//! where it has one, its file, its place in the file and the profile it was
//! found at, with what the file holds there and what was given.

use std::fmt;

use caliper_contracts::doc::Doc;

/// The kind of a difference (`spec/format.md`, Checking the corpus).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Kind {
    /// The corpus's own form.
    Index,
    /// `normalized.yaml`: read's output.
    Normalized,
    /// `resolved.yaml`, or a test's `resolved`: resolve's output.
    Resolved,
    /// `compiled.yaml`: the case's outcome, its signature, and each profile's
    /// determination, template and instances' outcomes.
    Compiled,
    /// The case's level: a determination that isn't `beyond_profile`
    /// immediately below it, or that is `solvable` at this implementation's
    /// own profile, or a level within that profile that is not pinned.
    Level,
    /// A test's outcome, and, for an accepted test, its witness and shapes.
    Outcome,
    /// A report, wherever it is.
    Report,
}

impl Kind {
    /// Every kind, in the spec's order.
    pub const ALL: [Kind; 7] = [
        Kind::Index,
        Kind::Normalized,
        Kind::Resolved,
        Kind::Compiled,
        Kind::Level,
        Kind::Outcome,
        Kind::Report,
    ];

    /// The kind's name, as the spec writes it.
    ///
    /// ```
    /// use caliper_contracts_cli::conformance::Kind;
    ///
    /// assert_eq!(Kind::Compiled.name(), "compiled");
    /// ```
    pub fn name(self) -> &'static str {
        match self {
            Kind::Index => "index",
            Kind::Normalized => "normalized",
            Kind::Resolved => "resolved",
            Kind::Compiled => "compiled",
            Kind::Level => "level",
            Kind::Outcome => "outcome",
            Kind::Report => "report",
        }
    }

    /// The kind a name names.
    ///
    /// ```
    /// use caliper_contracts_cli::conformance::Kind;
    ///
    /// assert_eq!(Kind::parse("report"), Some(Kind::Report));
    /// assert_eq!(Kind::parse("witness"), None);
    /// ```
    pub fn parse(name: &str) -> Option<Kind> {
        Kind::ALL.into_iter().find(|k| k.name() == name)
    }
}

impl fmt::Display for Kind {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// One difference, with its place.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Finding {
    /// The case's id, its path from the corpus's folder, such as
    /// `levels/l0/rounds`; or, for a group's own form, the group's, `.` for the
    /// corpus's own.
    pub case: String,
    /// The test, where the difference is in one.
    pub test: Option<String>,
    /// The difference's kind.
    pub kind: Kind,
    /// The file, relative to the case's folder, or to the group's for its
    /// own form: its `index.yaml`, or `<name>/` for an entry's folder.
    pub file: String,
    /// The label of the profile the difference was found at, where it was
    /// found at one.
    pub profile: Option<String>,
    /// The place in the file: a path into its document, such as
    /// `profiles.L2.template.call[0]`, or an index's entry, `entries[3]`.
    pub path: Option<String>,
    /// What the file holds there, or, for the corpus's form, what the form
    /// requires.
    pub expected: Option<Doc>,
    /// What this implementation gives there, or, for the corpus's form, what
    /// the corpus holds.
    pub got: Option<Doc>,
}

impl Finding {
    /// A difference in the case's level (`spec/format.md`, A case's level),
    /// in `compiled.yaml` at its `level`, found at a profile: what the level
    /// requires there, and what this implementation gives.
    ///
    /// ```
    /// use caliper_contracts_cli::conformance::Finding;
    ///
    /// let f =
    ///     Finding::level("levels/l2/blocks", "L1", "beyond_profile", "solvable");
    /// assert_eq!(
    ///     f.to_string(),
    ///     "compiled.yaml: level (at L1): expected beyond_profile, got solvable"
    /// );
    /// ```
    pub fn level(
        case: &str,
        profile: &str,
        expected: impl Into<String>,
        got: impl Into<String>,
    ) -> Finding {
        Finding {
            case: case.to_string(),
            test: None,
            kind: Kind::Level,
            file: "compiled.yaml".to_string(),
            profile: Some(profile.to_string()),
            path: Some("level".to_string()),
            expected: Some(Doc::Str(expected.into())),
            got: Some(Doc::Str(got.into())),
        }
    }

    /// A difference in the corpus's form: what the form requires, and what
    /// is there.
    pub fn index(
        case: &str,
        file: &str,
        path: Option<String>,
        expected: impl Into<String>,
        got: impl Into<String>,
    ) -> Finding {
        Finding {
            case: case.to_string(),
            test: None,
            kind: Kind::Index,
            file: file.to_string(),
            profile: None,
            path,
            expected: Some(Doc::Str(expected.into())),
            got: Some(Doc::Str(got.into())),
        }
    }

    /// The finding as a document, for `--format yaml`: `{case, test, kind,
    /// file, at: {profile, path}, expected, got}`, each part only where the
    /// finding has it.
    ///
    /// ```
    /// use caliper_contracts_cli::conformance::Finding;
    ///
    /// let f = Finding::index("levels/l0/rounds", "contract.yaml", None, "rounds", "round");
    /// assert_eq!(
    ///     f.to_doc().to_flow(),
    ///     "{case: \"levels/l0/rounds\", kind: index, file: contract.yaml, expected: rounds, got: round}"
    /// );
    /// ```
    pub fn to_doc(&self) -> Doc {
        let mut entries = vec![("case", Doc::str(&self.case))];
        if let Some(t) = &self.test {
            entries.push(("test", Doc::str(t)));
        }
        entries.push(("kind", Doc::str(self.kind.name())));
        entries.push(("file", Doc::str(&self.file)));
        let mut at = Vec::new();
        if let Some(p) = &self.profile {
            at.push(("profile", Doc::str(p)));
        }
        if let Some(p) = &self.path {
            at.push(("path", Doc::str(p)));
        }
        if !at.is_empty() {
            entries.push(("at", Doc::map(at)));
        }
        if let Some(e) = &self.expected {
            entries.push(("expected", e.clone()));
        }
        if let Some(g) = &self.got {
            entries.push(("got", g.clone()));
        }
        Doc::map(entries)
    }
}

impl fmt::Display for Finding {
    /// One line: the file, the place in it, the profile, then what the file
    /// holds and what was given, `absent` where there is nothing.
    ///
    /// ```
    /// use caliper_contracts::doc::Doc;
    /// use caliper_contracts_cli::conformance::{
    ///     Finding,
    ///     Kind,
    /// };
    ///
    /// let f = Finding {
    ///     case: "l2/cancelled".into(),
    ///     test: Some("two".into()),
    ///     kind: Kind::Outcome,
    ///     file: "tests/two.yaml".into(),
    ///     profile: Some("L2".into()),
    ///     path: Some("expect.witness.w".into()),
    ///     expected: Some(Doc::str("2")),
    ///     got: None,
    /// };
    /// assert_eq!(
    ///     f.to_string(),
    ///     "tests/two.yaml: expect.witness.w (at L2): expected \"2\", got absent"
    /// );
    /// ```
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        let show = |d: &Option<Doc>| match d {
            None => "absent".to_string(),
            Some(Doc::Str(s)) if matches!(self.kind, Kind::Index | Kind::Level) => s.clone(),
            Some(d) => d.to_flow(),
        };
        write!(f, "{}", self.file)?;
        if let Some(p) = &self.path {
            write!(f, ": {p}")?;
        }
        if let Some(p) = &self.profile {
            write!(f, " (at {p})")?;
        }
        write!(
            f,
            ": expected {}, got {}",
            show(&self.expected),
            show(&self.got)
        )
    }
}
