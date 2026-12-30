//! The corpus's folders: loaded, checked for their own form, and assembled
//! into case documents and results (`spec/format.md`, The corpus).
//!
//! [`Corpus::load`] reads a corpus directory as [`Topic`]s, each with its
//! `INDEX.md` checked against its case folders, and each case folder as a
//! [`CaseFolder`]: its files, [`CaseFiles`], when the folder keeps the form
//! (`spec/format.md`, Checking the corpus), or the [`Finding`]s of kind
//! `index` that say how it breaks it. A case that keeps the form assembles
//! its case document ([`CaseFiles::case_document`]) and, at each profile it
//! is pinned at, its expected result ([`CaseFiles::expected`]).
//!
//! The form is checked from the files alone, apart from any implementation.
//! `normalized.yaml` and `resolved.yaml` are read only for what the form
//! needs of them: whether read and resolve have problems, and where.

use std::{
    collections::BTreeSet,
    fs,
    io,
    path::{
        Path,
        PathBuf,
    },
};

use caliper_contracts::{
    case::{
        Description,
        Label,
    },
    doc::Doc,
    profile::{
        Extension,
        Level,
        Profile,
    },
    yaml::{
        self,
        Node,
        Scalar,
        ScalarValue,
    },
};

use super::finding::Finding;

/// The corpus: its topics, in name order.
#[derive(Clone, Debug)]
pub struct Corpus {
    /// The corpus's directory.
    pub root: PathBuf,
    /// Its topics, in name order.
    pub topics: Vec<Topic>,
}

/// A topic: a folder of cases, listed by its `INDEX.md`.
#[derive(Clone, Debug)]
pub struct Topic {
    /// The topic's name: its folder's.
    pub name: String,
    /// Its cases: in its `INDEX.md`'s order, then those it doesn't list, in
    /// name order.
    pub cases: Vec<CaseFolder>,
    /// How its `INDEX.md` breaks the form, if it does.
    pub index: Vec<Finding>,
}

/// A case's folder: its files, or how it breaks the form.
#[derive(Clone, Debug)]
pub struct CaseFolder {
    /// The case's id, `<topic>/<name>`.
    pub id: String,
    /// The case's folder.
    pub dir: PathBuf,
    /// The case's files, when the folder keeps the form; otherwise how it
    /// breaks it, kind `index`.
    pub files: Result<CaseFiles, Vec<Finding>>,
    /// The contract's label, where it is held to the form: the topic's index
    /// agrees with it.
    pub label: Option<String>,
}

/// A case's files, read: what assembles its case document and its results.
#[derive(Clone, Debug)]
pub struct CaseFiles {
    /// `contract.yaml`, or `None` when YAML can't read it.
    pub contract: Option<Node>,
    /// `instances.yaml`, where the case has one: its node, or `None` when
    /// YAML can't read it.
    pub instances: Option<Option<Node>>,
    /// The tests, in their order.
    pub tests: Vec<TestFile>,
    /// `compiled.yaml`.
    pub compiled: Compiled,
}

/// A test, `tests/<name>.yaml`.
#[derive(Clone, Debug)]
pub struct TestFile {
    /// Its name: its file's.
    pub name: String,
    /// Its label.
    pub label: String,
    /// Its invocation's `instance`, as written.
    pub instance: Option<Node>,
    /// Its invocation's `shapes`, as written.
    pub given: Option<Node>,
    /// Its outcome wherever it runs, unless `except` names the profile.
    pub expect: Option<Doc>,
    /// Its outcome at a pinned profile where it differs from `expect`, by the
    /// profile's label.
    pub except: Vec<(String, Doc)>,
}

/// `compiled.yaml`: what the case's results share, and each pinned profile's
/// own parts.
#[derive(Clone, Debug)]
pub enum Compiled {
    /// The case is invalid, with these problems, the same at every profile.
    Invalid {
        /// The case's problems.
        problems: Doc,
    },
    /// The case is valid.
    Valid {
        /// Its signature.
        signature: Doc,
        /// The profiles it is pinned at, in profile order.
        pins: Vec<Pin>,
    },
}

/// A profile a valid case is pinned at, with its own parts of the result.
#[derive(Clone, Debug)]
pub struct Pin {
    /// The profile's label.
    pub label: String,
    /// The profile.
    pub profile: Profile,
    /// The determination's outcome there.
    pub determination: Doc,
    /// The complete template there.
    pub template: Doc,
    /// The instances' outcomes there, where the case has instances.
    pub instances: Option<Doc>,
}

impl Pin {
    /// Whether a test runs here: the determination is `solvable`, and the
    /// test's instance is `instantiated`, or it names none.
    pub fn runs(
        &self,
        test: &TestFile,
    ) -> bool {
        let solvable = self.determination.get("outcome").and_then(Doc::as_str) == Some("solvable");
        let instantiated = match &test.instance {
            None => true,
            Some(node) => {
                node.as_scalar()
                    .and_then(Scalar::as_str)
                    .and_then(|name| self.instances.as_ref()?.get(name)?.get("outcome")?.as_str())
                    == Some("instantiated")
            }
        };
        solvable && instantiated
    }
}

impl CaseFiles {
    /// The case document (`spec/format.md`, A case's folder):
    /// `contract.yaml`'s value as `contract`, `instances.yaml`'s as
    /// `instances`, and, as `invocations`, an invocation for each test, in
    /// the tests' order, `{instance, shapes}` from its `instance` and
    /// `given`. `None` when YAML can't read one of the files.
    ///
    /// ```
    /// use caliper_contracts::yaml;
    /// use caliper_contracts_cli::conformance::{
    ///     CaseFiles,
    ///     Compiled,
    ///     TestFile,
    /// };
    ///
    /// let node = |t: &str| yaml::read(t).unwrap();
    /// let files = CaseFiles {
    ///     contract: Some(node("{name: c, for_some: {b: {domain: int}}, accepts: {x: [b]}}")),
    ///     instances: None,
    ///     tests: vec![TestFile {
    ///         name: "fits".into(),
    ///         label: "fits".into(),
    ///         instance: None,
    ///         given: Some(node("{x: [3]}")),
    ///         expect: None,
    ///         except: vec![],
    ///     }],
    ///     compiled: Compiled::Invalid {
    ///         problems: caliper_contracts::doc::Doc::List(vec![]),
    ///     },
    /// };
    /// assert_eq!(
    ///     files.case_document(),
    ///     Some(node(
    ///         "contract: {name: c, for_some: {b: {domain: int}}, accepts: {x: [b]}}
    /// invocations: {fits: {shapes: {x: [3]}}}"
    ///     ))
    /// );
    /// ```
    pub fn case_document(&self) -> Option<Node> {
        let key = |k: &str, v: Node| (Scalar::string(k), v);
        let mut doc = vec![key("contract", self.contract.clone()?)];
        if let Some(instances) = &self.instances {
            doc.push(key("instances", instances.clone()?));
        }
        if !self.tests.is_empty() {
            let invocations = self.tests.iter().map(|t| {
                let mut inv = Vec::new();
                if let Some(i) = &t.instance {
                    inv.push(key("instance", i.clone()));
                }
                if let Some(g) = &t.given {
                    inv.push(key("shapes", g.clone()));
                }
                key(&t.name, Node::Map(inv))
            });
            doc.push(key("invocations", Node::Map(invocations.collect())));
        }
        Some(Node::Map(doc))
    }

    /// The case's result at a pinned profile (`spec/format.md`, A case's
    /// results): its `profile`; `compiled.yaml`'s `outcome` and `signature`;
    /// the pin's `determination`, `template` and `instances`; and, where the
    /// determination is `solvable` and the case has a test, `invocations`:
    /// each test's `except` entry for the profile, or else its `expect`, or
    /// `not_run` where it doesn't run.
    pub fn expected_at(
        &self,
        signature: &Doc,
        pin: &Pin,
    ) -> Doc {
        let mut doc = vec![
            ("profile", profile_doc(&pin.profile)),
            ("outcome", Doc::str("valid")),
            ("signature", signature.clone()),
            ("determination", pin.determination.clone()),
            ("template", pin.template.clone()),
        ];
        if let Some(instances) = &pin.instances {
            doc.push(("instances", instances.clone()));
        }
        let solvable = pin.determination.get("outcome").and_then(Doc::as_str) == Some("solvable");
        if solvable && !self.tests.is_empty() {
            let outcomes = self.tests.iter().map(|t| {
                let outcome = if pin.runs(t) {
                    t.except
                        .iter()
                        .find(|(label, _)| *label == pin.label)
                        .map(|(_, d)| d.clone())
                        .or_else(|| t.expect.clone())
                        .unwrap_or(Doc::Null)
                } else {
                    not_run()
                };
                (t.name.clone(), outcome)
            });
            doc.push(("invocations", Doc::map(outcomes)));
        }
        Doc::map(doc)
    }

    /// The case's expected results: at each profile it is pinned at, with
    /// the pin; or, for an invalid case, the one result it has at every
    /// profile, made at `profile`.
    pub fn expected(
        &self,
        profile: &Profile,
    ) -> Vec<(Option<&Pin>, Doc)> {
        match &self.compiled {
            Compiled::Invalid { problems } => vec![(
                None,
                Doc::map([
                    ("profile", profile_doc(profile)),
                    ("outcome", Doc::str("invalid")),
                    ("problems", problems.clone()),
                ]),
            )],
            Compiled::Valid { signature, pins } => pins
                .iter()
                .map(|pin| (Some(pin), self.expected_at(signature, pin)))
                .collect(),
        }
    }
}

/// An invocation's outcome where its instance is not `instantiated`.
fn not_run() -> Doc {
    Doc::map([("outcome", Doc::str("not_run"))])
}

/// A result's `profile`, `{level, extensions}`.
pub(crate) fn profile_doc(p: &Profile) -> Doc {
    Doc::map([
        ("level", Doc::str(p.level().name())),
        (
            "extensions",
            Doc::List(p.extensions().map(|e| Doc::str(e.name())).collect()),
        ),
    ])
}

/// Profile order: by level, then by extensions, fewer first, then by the
/// extensions in the spec's order.
fn profile_key(p: &Profile) -> (Level, usize, Vec<Extension>) {
    let extensions: Vec<Extension> = p.extensions().collect();
    (p.level(), extensions.len(), extensions)
}

/// The keys a test may hold.
const TEST_KEYS: [&str; 8] = [
    "name",
    "label",
    "description",
    "instance",
    "given",
    "resolved",
    "expect",
    "except",
];

impl Corpus {
    /// Reads the corpus under a directory: each folder is a topic, and each
    /// folder of a topic a case. Files beside the topics, such as a
    /// `README.md`, are not part of it.
    ///
    /// # Errors
    ///
    /// An I/O error when a directory can't be listed.
    pub fn load(root: &Path) -> io::Result<Corpus> {
        let mut topics = Vec::new();
        for dir in subdirs(root)? {
            topics.push(Topic::load(&dir)?);
        }
        Ok(Corpus {
            root: root.to_path_buf(),
            topics,
        })
    }

    /// Every case, in the topics' order and each topic's.
    pub fn cases(&self) -> impl Iterator<Item = &CaseFolder> {
        self.topics.iter().flat_map(|t| &t.cases)
    }
}

/// The folders under a directory, in name order, hidden ones left out.
fn subdirs(dir: &Path) -> io::Result<Vec<PathBuf>> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() && !file_name(&path).starts_with('.') {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

fn file_name(path: &Path) -> String {
    path.file_name()
        .map(|n| n.to_string_lossy().to_string())
        .unwrap_or_default()
}

/// A line of an index: `* [<name>](<name><suffix>) - <label>`.
fn index_line<'a>(
    line: &'a str,
    suffix: &str,
) -> Option<(&'a str, &'a str)> {
    let rest = line.strip_prefix("* [")?;
    let (name, rest) = rest.split_once("](")?;
    let label = rest
        .strip_prefix(name)?
        .strip_prefix(suffix)?
        .strip_prefix(") - ")?;
    Some((name, label))
}

/// An index's lines, each with its number, counted from 1; blank lines left
/// out.
fn index_lines(text: &str) -> impl Iterator<Item = (usize, &str)> {
    text.lines()
        .enumerate()
        .filter(|(_, l)| !l.trim().is_empty())
        .map(|(i, l)| (i + 1, l))
}

/// Checks an index against what it lists, both ways: every line is a line of
/// the form, names an entry, and once; every entry is listed; and each line's
/// label is its entry's, where the entry's label is held to the form. Gives
/// the names in the index's order, then those it leaves out, and the
/// findings.
fn check_index(
    case: &str,
    file: &str,
    text: &str,
    suffix: &str,
    entries: &[(String, Option<String>)],
) -> (Vec<String>, Vec<Finding>) {
    let mut findings = Vec::new();
    let mut order: Vec<String> = Vec::new();
    for (n, line) in index_lines(text) {
        let at = Some(format!("line {n}"));
        let Some((name, label)) = index_line(line, suffix) else {
            findings.push(Finding::index(
                case,
                file,
                at,
                format!("* [<name>](<name>{suffix}) - <label>"),
                line,
            ));
            continue;
        };
        let Some((_, own)) = entries.iter().find(|(e, _)| e == name) else {
            findings.push(Finding::index(
                case,
                file,
                at,
                "a name in this folder",
                name,
            ));
            continue;
        };
        if order.iter().any(|o| o == name) {
            findings.push(Finding::index(
                case,
                file,
                at,
                format!("{name} listed once"),
                format!("{name} listed again"),
            ));
            continue;
        }
        if let Some(own) = own
            && own != label
        {
            findings.push(Finding::index(case, file, at, own.clone(), label));
        }
        order.push(name.to_string());
    }
    for (name, _) in entries {
        if !order.contains(name) {
            findings.push(Finding::index(
                case,
                file,
                None,
                format!("{name} listed"),
                "not listed",
            ));
            order.push(name.clone());
        }
    }
    (order, findings)
}

impl Topic {
    /// Reads a topic's folder: its `INDEX.md` and each case's folder.
    fn load(dir: &Path) -> io::Result<Topic> {
        let name = file_name(dir);
        let mut cases: Vec<CaseFolder> = Vec::new();
        for case in subdirs(dir)? {
            cases.push(CaseFolder::load(&name, &case)?);
        }
        // Each case's label, where it is held to the form.
        let entries: Vec<(String, Option<String>)> = cases
            .iter()
            .map(|c| (file_name(&c.dir), c.label.clone()))
            .collect();
        let index = match fs::read_to_string(dir.join("INDEX.md")) {
            Ok(text) => {
                let (order, findings) = check_index(&name, "INDEX.md", &text, "/", &entries);
                cases.sort_by_key(|c| order.iter().position(|o| *o == file_name(&c.dir)));
                findings
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                vec![Finding::index(&name, "INDEX.md", None, "a file", "none")]
            }
            Err(e) => return Err(e),
        };
        Ok(Topic { name, cases, index })
    }
}

/// A file of a case's folder, read as YAML: `None` when it is absent,
/// `Some(Err)` when YAML can't read it.
fn yaml_file(path: &Path) -> io::Result<Option<Result<Node, String>>> {
    match fs::read_to_string(path) {
        Ok(text) => Ok(Some(yaml::read(&text).map_err(|e| e.to_string()))),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

/// A map's value at a key.
fn node_get<'n>(
    node: &'n Node,
    key: &str,
) -> Option<&'n Node> {
    match node {
        Node::Map(entries) => entries
            .iter()
            .find(|(k, _)| k.value == ScalarValue::Str && k.text == key)
            .map(|(_, v)| v),
        _ => None,
    }
}

/// A node's string, when it is one.
fn node_str(node: &Node) -> Option<&str> {
    node.as_scalar().and_then(Scalar::as_str)
}

/// Gathers the findings of one case folder.
struct Checker<'a> {
    id: &'a str,
    findings: Vec<Finding>,
}

impl Checker<'_> {
    fn add(
        &mut self,
        file: &str,
        path: Option<&str>,
        expected: impl Into<String>,
        got: impl Into<String>,
    ) {
        self.findings.push(Finding::index(
            self.id,
            file,
            path.map(String::from),
            expected,
            got,
        ));
    }

    /// A file that must be there and that YAML must read.
    fn required(
        &mut self,
        dir: &Path,
        file: &str,
    ) -> io::Result<Option<Node>> {
        Ok(match yaml_file(&dir.join(file))? {
            Some(Ok(node)) => Some(node),
            Some(Err(e)) => {
                self.add(file, None, "YAML", e);
                None
            }
            None => {
                self.add(file, None, "a file", "none");
                None
            }
        })
    }

    /// A `name` that must be `own`, and a `label` and a `description` that
    /// must keep the text rules, the description optional where
    /// `description_optional`. Each is skipped where `exempt` says.
    fn described(
        &mut self,
        file: &str,
        node: &Node,
        own: &str,
        description_optional: bool,
        exempt: &dyn Fn(&str) -> bool,
    ) {
        if !exempt("name") {
            match node_get(node, "name").map(node_str) {
                Some(Some(name)) if name == own => {}
                Some(Some(name)) => self.add(file, Some("name"), own, name),
                Some(None) => self.add(file, Some("name"), own, "not a string"),
                None => self.add(file, Some("name"), own, "none"),
            }
        }
        if !exempt("label") {
            match node_get(node, "label").map(node_str) {
                Some(Some(label)) => {
                    if let Err(e) = Label::try_new(label) {
                        self.add(
                            file,
                            Some("label"),
                            "a label by the text rules",
                            e.to_string(),
                        );
                    }
                }
                Some(None) => self.add(file, Some("label"), "a string", "not a string"),
                None => self.add(file, Some("label"), "a label", "none"),
            }
        }
        if !exempt("description") {
            match node_get(node, "description").map(node_str) {
                Some(Some(text)) => {
                    if let Err(e) = Description::try_new(text) {
                        self.add(
                            file,
                            Some("description"),
                            "a description by the text rules",
                            e.to_string(),
                        );
                    }
                }
                Some(None) => self.add(file, Some("description"), "a string", "not a string"),
                None if description_optional => {}
                None => self.add(file, Some("description"), "a description", "none"),
            }
        }
    }

    /// `compiled.yaml`, read into its parts.
    fn compiled(
        &mut self,
        node: &Node,
        has_instances: bool,
    ) -> Option<Compiled> {
        const FILE: &str = "compiled.yaml";
        let doc = Doc::from_yaml(node);
        let Doc::Map(entries) = &doc else {
            self.add(FILE, None, "a map", "not a map");
            return None;
        };
        for (k, _) in entries {
            if !["level", "outcome", "problems", "signature", "profiles"].contains(&k.as_str()) {
                self.add(FILE, Some(k), "no such key", "a key");
            }
        }
        let outcome = doc.get("outcome").and_then(Doc::as_str);
        let compiled = match outcome {
            Some("invalid") => {
                for k in ["signature", "profiles"] {
                    if doc.get(k).is_some() {
                        self.add(FILE, Some(k), "absent, the case being invalid", "present");
                    }
                }
                match doc.get("problems") {
                    Some(problems @ Doc::List(_)) => Compiled::Invalid {
                        problems: problems.clone(),
                    },
                    _ => {
                        self.add(FILE, Some("problems"), "a list", "none");
                        return None;
                    }
                }
            }
            Some("valid") => {
                if doc.get("problems").is_some() {
                    self.add(
                        FILE,
                        Some("problems"),
                        "absent, the case being valid",
                        "present",
                    );
                }
                let Some(signature) = doc.get("signature") else {
                    self.add(FILE, Some("signature"), "a signature", "none");
                    return None;
                };
                let Some(Doc::Map(profiles)) = doc.get("profiles") else {
                    self.add(FILE, Some("profiles"), "a map", "none");
                    return None;
                };
                let mut pins: Vec<Pin> = Vec::new();
                for (label, entry) in profiles {
                    let at = format!("profiles.{label}");
                    let Some(profile) = Profile::parse_label(label).filter(|p| p.label() == *label)
                    else {
                        self.add(FILE, Some(&at), "a profile's label", label.clone());
                        continue;
                    };
                    if let Some(last) = pins.last()
                        && profile_key(&last.profile) >= profile_key(&profile)
                    {
                        self.add(
                            FILE,
                            Some(&at),
                            format!("a profile after {}, in profile order", last.label),
                            label.clone(),
                        );
                    }
                    let Doc::Map(parts) = entry else {
                        self.add(FILE, Some(&at), "a map", "not a map");
                        continue;
                    };
                    for (k, _) in parts {
                        if !["determination", "template", "instances"].contains(&k.as_str()) {
                            self.add(FILE, Some(&format!("{at}.{k}")), "no such key", "a key");
                        }
                    }
                    let determination = entry.get("determination");
                    if determination
                        .and_then(|d| d.get("outcome"))
                        .and_then(Doc::as_str)
                        .is_none()
                    {
                        self.add(
                            FILE,
                            Some(&format!("{at}.determination")),
                            "a determination, with its outcome",
                            "none",
                        );
                    }
                    let template = entry.get("template");
                    if template.is_none() {
                        self.add(FILE, Some(&format!("{at}.template")), "a template", "none");
                    }
                    let instances = entry.get("instances");
                    match (has_instances, instances) {
                        (true, Some(Doc::Map(_))) | (false, None) => {}
                        (true, _) => self.add(
                            FILE,
                            Some(&format!("{at}.instances")),
                            "the instances' outcomes, a map",
                            "none",
                        ),
                        (false, Some(_)) => self.add(
                            FILE,
                            Some(&format!("{at}.instances")),
                            "absent, the case having no instances",
                            "present",
                        ),
                    }
                    pins.push(Pin {
                        label: label.clone(),
                        profile,
                        determination: determination.cloned().unwrap_or(Doc::Null),
                        template: template.cloned().unwrap_or(Doc::Null),
                        instances: instances.cloned(),
                    });
                }
                Compiled::Valid {
                    signature: signature.clone(),
                    pins,
                }
            }
            _ => {
                self.add(FILE, Some("outcome"), "valid or invalid", "neither");
                return None;
            }
        };
        Some(compiled)
    }

    /// A test's file, read and held to the form, but for what depends on the
    /// pinned profiles. `resolves` is whether the case resolves, where
    /// `compiled.yaml` says.
    fn test(
        &mut self,
        path: &Path,
        resolves: Option<bool>,
    ) -> io::Result<Option<TestFile>> {
        let name = path
            .file_stem()
            .map(|s| s.to_string_lossy().to_string())
            .unwrap_or_default();
        let file = format!("tests/{name}.yaml");
        let node = match yaml_file(path)? {
            Some(Ok(node)) => node,
            Some(Err(e)) => {
                self.add(&file, None, "YAML", e);
                return Ok(None);
            }
            None => return Ok(None),
        };
        let Node::Map(entries) = &node else {
            self.add(&file, None, "a map", "not a map");
            return Ok(None);
        };
        for (k, _) in entries {
            if !TEST_KEYS.contains(&k.text.as_str()) {
                self.add(&file, Some(&k.text), "no such key", "a key");
            }
        }
        self.described(&file, &node, &name, true, &|_| false);
        match (resolves, node_get(&node, "resolved").is_some()) {
            (Some(true), false) => self.add(
                &file,
                Some("resolved"),
                "the invocation as resolved, the case resolving",
                "none",
            ),
            (Some(false), true) => self.add(
                &file,
                Some("resolved"),
                "absent, the case not resolving",
                "present",
            ),
            _ => {}
        }
        let mut except = Vec::new();
        match node_get(&node, "except").map(Doc::from_yaml) {
            None => {}
            Some(Doc::Map(entries)) => except = entries,
            Some(_) => self.add(&file, Some("except"), "a map", "not a map"),
        }
        Ok(Some(TestFile {
            label: node_get(&node, "label")
                .and_then(node_str)
                .unwrap_or_default()
                .to_string(),
            instance: node_get(&node, "instance").cloned(),
            given: node_get(&node, "given").cloned(),
            expect: node_get(&node, "expect").map(Doc::from_yaml),
            except,
            name,
        }))
    }

    /// The tests' `expect` and `except` against where each runs.
    fn claims(
        &mut self,
        tests: &[TestFile],
        compiled: &Compiled,
    ) {
        let pins: &[Pin] = match compiled {
            Compiled::Valid { pins, .. } => pins,
            Compiled::Invalid { .. } => &[],
        };
        for t in tests {
            let file = format!("tests/{}.yaml", t.name);
            let runs = pins.iter().any(|p| p.runs(t));
            match (runs, t.expect.is_some()) {
                (true, false) => self.add(
                    &file,
                    Some("expect"),
                    "the test's outcome, the test running at a pinned profile",
                    "none",
                ),
                (false, true) => self.add(
                    &file,
                    Some("expect"),
                    "absent, the test running at no pinned profile",
                    "present",
                ),
                _ => {}
            }
            for (label, _) in &t.except {
                if !pins.iter().any(|p| p.label == *label && p.runs(t)) {
                    self.add(
                        &file,
                        Some(&format!("except.{label}")),
                        "a pinned profile where the test runs",
                        label.clone(),
                    );
                }
            }
        }
    }
}

impl CaseFolder {
    /// Reads a case's folder, and checks its form.
    fn load(
        topic: &str,
        dir: &Path,
    ) -> io::Result<CaseFolder> {
        let name = file_name(dir);
        let id = format!("{topic}/{name}");
        let mut c = Checker {
            id: &id,
            findings: Vec::new(),
        };
        let contract = yaml_file(&dir.join("contract.yaml"))?;
        if contract.is_none() {
            c.add("contract.yaml", None, "a file", "none");
        }
        let normalized = c.required(dir, "normalized.yaml")?;
        let compiled = c.required(dir, "compiled.yaml")?;
        let resolved = yaml_file(&dir.join("resolved.yaml"))?;
        let instances = yaml_file(&dir.join("instances.yaml"))?;

        // Read's problems, by path: a contract's `name`, `label` or
        // `description` that read refuses is not held to the form.
        let read_problems: Option<BTreeSet<String>> = normalized.as_ref().and_then(|n| {
            let Doc::List(problems) = Doc::from_yaml(node_get(n, "problems")?) else {
                return Some(BTreeSet::new());
            };
            Some(
                problems
                    .iter()
                    .filter_map(|p| Some(p.get("at")?.as_str()?.to_string()))
                    .collect(),
            )
        });
        match (&read_problems, &resolved) {
            (Some(_), Some(_)) => c.add(
                "resolved.yaml",
                None,
                "absent, read having problems",
                "present",
            ),
            (None, None) if normalized.is_some() => c.add(
                "resolved.yaml",
                None,
                "a file, read having no problems",
                "none",
            ),
            _ => {}
        }
        if let Some(Err(e)) = &resolved {
            c.add("resolved.yaml", None, "YAML", e.clone());
        }
        // `compiled.yaml`, whose outcome says whether the case resolves.
        let before = c.findings.len();
        let compiled = compiled.and_then(|n| c.compiled(&n, instances.is_some()));
        let compiled_whole = c.findings.len() == before;
        let resolves = compiled
            .as_ref()
            .map(|c| matches!(c, Compiled::Valid { .. }));

        if let Some(Ok(contract)) = &contract {
            let exempt = |key: &str| read_problems.as_ref().is_some_and(|p| p.contains(key));
            if matches!(contract, Node::Map(_)) {
                c.described("contract.yaml", contract, &name, false, &exempt);
            } else if read_problems.is_none() {
                c.add("contract.yaml", None, "a map", "not a map");
            }
        }

        let mut tests: Vec<TestFile> = Vec::new();
        let tests_dir = dir.join("tests");
        let mut test_index = None;
        if tests_dir.is_dir() {
            let mut paths: Vec<PathBuf> = Vec::new();
            for entry in fs::read_dir(&tests_dir)? {
                let path = entry?.path();
                if path.extension().is_some_and(|e| e == "yaml") && path.is_file() {
                    paths.push(path);
                }
            }
            // The names' order, by code point.
            paths.sort_by_key(|p| file_name(p));
            for path in paths {
                if let Some(t) = c.test(&path, resolves)? {
                    tests.push(t);
                }
            }
            match fs::read_to_string(tests_dir.join("INDEX.md")) {
                Ok(text) => test_index = Some(text),
                Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                Err(e) => return Err(e),
            }
        }
        if let Some(text) = test_index {
            let entries: Vec<(String, Option<String>)> = tests
                .iter()
                .map(|t| (t.name.clone(), Some(t.label.clone())))
                .collect();
            let (order, findings) = check_index(&id, "tests/INDEX.md", &text, ".yaml", &entries);
            c.findings.extend(findings);
            tests.sort_by_key(|t| order.iter().position(|o| *o == t.name));
        }

        if let Some(compiled) = &compiled
            && compiled_whole
        {
            c.claims(&tests, compiled);
        }

        let label = match &contract {
            Some(Ok(node)) if !read_problems.as_ref().is_some_and(|p| p.contains("label")) => {
                node_get(node, "label").and_then(node_str).map(String::from)
            }
            _ => None,
        };
        let findings = c.findings;
        let files = match compiled {
            Some(compiled) if findings.is_empty() => Ok(CaseFiles {
                contract: contract.and_then(Result::ok),
                instances: instances.map(Result::ok),
                tests,
                compiled,
            }),
            _ => Err(findings),
        };
        Ok(CaseFolder {
            id,
            dir: dir.to_path_buf(),
            files,
            label,
        })
    }
}

#[cfg(test)]
mod tests {
    use caliper_contracts::{
        determine::implemented_profile,
        rational::Rat,
    };
    use proptest::prelude::*;

    use super::*;
    use crate::conformance::testing::{
        Scratch,
        edit,
        replace,
        tiny,
    };

    /// The corpus the files make.
    fn load(files: &[(String, String)]) -> (Scratch, Corpus) {
        let s = Scratch::with(files);
        let corpus = Corpus::load(s.path()).unwrap();
        (s, corpus)
    }

    /// The form's findings for the files: the topic's index's, then the
    /// case's, each as `file: path`.
    fn findings(files: &[(String, String)]) -> Vec<String> {
        let (_s, corpus) = load(files);
        let topic = &corpus.topics[0];
        let mut out: Vec<&Finding> = topic.index.iter().collect();
        for c in &topic.cases {
            if let Err(f) = &c.files {
                out.extend(f);
            }
        }
        out.iter()
            .map(|f| match &f.path {
                Some(p) => format!("{}: {p}", f.file),
                None => f.file.clone(),
            })
            .collect()
    }

    fn assert_finds(
        files: Vec<(String, String)>,
        want: &[&str],
    ) {
        assert_eq!(findings(&files), want);
    }

    #[test]
    fn the_tiny_corpus_keeps_the_form() {
        let (_s, corpus) = load(&tiny());
        assert_eq!(corpus.topics.len(), 1);
        let topic = &corpus.topics[0];
        assert_eq!(topic.name, "t");
        assert!(topic.index.is_empty(), "{:?}", topic.index);
        let case = &topic.cases[0];
        assert_eq!(case.id, "t/tiny");
        assert_eq!(case.label.as_deref(), Some("One variable"));
        let files = case.files.as_ref().unwrap();
        let names: Vec<&str> = files.tests.iter().map(|t| t.name.as_str()).collect();
        assert_eq!(names, ["fits", "low", "unrun"]);
    }

    #[test]
    fn the_case_document_is_assembled_from_the_files() {
        let (_s, corpus) = load(&tiny());
        let files = corpus.topics[0].cases[0].files.as_ref().unwrap();
        let want = yaml::read(
            "\
contract:
  name: tiny
  label: One variable
  description: A variable read from a dim.
  params: {k: {domain: int, ge: 1}}
  for_some: {b: {domain: int, ge: 1}}
  accepts: {x: [b]}
  yields: {y: [[$mul, b, k]]}
instances: {two: {k: 2}, zero: {k: 0}}
invocations:
  fits: {instance: two, shapes: {x: [3]}}
  low: {instance: two, shapes: {x: [0]}}
  unrun: {instance: zero, shapes: {x: [3]}}
",
        )
        .unwrap();
        assert_eq!(files.case_document(), Some(want));
    }

    #[test]
    fn the_result_is_assembled_from_the_files() {
        let (_s, corpus) = load(&tiny());
        let files = corpus.topics[0].cases[0].files.as_ref().unwrap();
        let expected = files.expected(&implemented_profile());
        assert_eq!(expected.len(), 1);
        let (pin, doc) = &expected[0];
        assert_eq!(pin.unwrap().label, "L0");
        let invocations = doc.get("invocations").unwrap();
        let outcome = |t: &str| invocations.get(t)?.get("outcome")?.as_str();
        assert_eq!(outcome("fits"), Some("accepted"));
        assert_eq!(outcome("low"), Some("rejected"));
        assert_eq!(outcome("unrun"), Some("not_run"));
        assert_eq!(
            doc.get("profile").unwrap().to_flow(),
            "{level: L0, extensions: []}"
        );
    }

    #[test]
    fn a_tests_index_orders_the_tests() {
        let files = edit(
            tiny(),
            "t/tiny/tests/INDEX.md",
            Some(
                "* [unrun](unrun.yaml) - unrun\n\n* [fits](fits.yaml) - fits\n* [low](low.yaml) - x[0] is no dim\n",
            ),
        );
        let (_s, corpus) = load(&files);
        let files = corpus.topics[0].cases[0].files.as_ref().unwrap();
        let names: Vec<&str> = files.tests.iter().map(|t| t.name.as_str()).collect();
        assert_eq!(names, ["unrun", "fits", "low"]);
    }

    #[test]
    fn a_topics_index_orders_its_cases() {
        let mut files = tiny();
        for (p, t) in tiny() {
            if let Some(rest) = p.strip_prefix("t/tiny/") {
                files.push((
                    format!("t/also/{rest}"),
                    t.replace("name: tiny", "name: also"),
                ));
            }
        }
        let files = edit(
            files,
            "t/INDEX.md",
            Some("* [tiny](tiny/) - One variable\n* [also](also/) - One variable\n"),
        );
        let (_s, corpus) = load(&files);
        let ids: Vec<&str> = corpus.cases().map(|c| c.id.as_str()).collect();
        assert_eq!(ids, ["t/tiny", "t/also"]);
    }

    #[test]
    fn a_topic_index_breaks_the_form() {
        assert_finds(edit(tiny(), "t/INDEX.md", None), &["INDEX.md"]);
        assert_finds(
            edit(tiny(), "t/INDEX.md", Some("# Cases\n")),
            &["INDEX.md: line 1", "INDEX.md"],
        );
        assert_finds(
            edit(
                tiny(),
                "t/INDEX.md",
                Some("* [tiny](tiny/) - One variable\n* [gone](gone/) - Gone\n"),
            ),
            &["INDEX.md: line 2"],
        );
        assert_finds(
            edit(
                tiny(),
                "t/INDEX.md",
                Some("* [tiny](tiny/) - One variable\n* [tiny](tiny/) - One variable\n"),
            ),
            &["INDEX.md: line 2"],
        );
        assert_finds(
            edit(
                tiny(),
                "t/INDEX.md",
                Some("* [tiny](tiny/) - Two variables\n"),
            ),
            &["INDEX.md: line 1"],
        );
        assert_finds(
            edit(
                tiny(),
                "t/INDEX.md",
                Some("* [tiny](tiny.yaml) - One variable\n"),
            ),
            &["INDEX.md: line 1", "INDEX.md"],
        );
    }

    #[test]
    fn a_required_file_is_missing() {
        for file in ["contract", "normalized", "compiled"] {
            let path = format!("t/tiny/{file}.yaml");
            assert_finds(
                edit(tiny(), &path, None),
                &[format!("{file}.yaml").as_str()],
            );
        }
        assert_finds(
            edit(tiny(), "t/tiny/compiled.yaml", Some("outcome: [valid")),
            &["compiled.yaml"],
        );
    }

    #[test]
    fn resolved_is_there_exactly_when_read_has_no_problems() {
        assert_finds(
            edit(tiny(), "t/tiny/resolved.yaml", None),
            &["resolved.yaml"],
        );
        let read_fails = edit(
            tiny(),
            "t/tiny/normalized.yaml",
            Some("outcome: invalid\nproblems: [{at: for_some.b, code: wrong_kind}]\n"),
        );
        let found = findings(&read_fails);
        assert_eq!(found[0], "resolved.yaml");
    }

    #[test]
    fn a_contract_breaks_the_form() {
        let c = "t/tiny/contract.yaml";
        assert_finds(
            replace(tiny(), c, "name: tiny", "name: other"),
            &["contract.yaml: name"],
        );
        assert_finds(
            replace(
                tiny(),
                c,
                "label: One variable",
                "label: \"One\\tvariable\"",
            ),
            &["INDEX.md: line 1", "contract.yaml: label"],
        );
        assert_finds(
            replace(tiny(), c, "label: One variable\n", ""),
            &["contract.yaml: label"],
        );
        assert_finds(
            replace(tiny(), c, "description: A variable read from a dim.\n", ""),
            &["contract.yaml: description"],
        );
        assert_finds(
            replace(
                tiny(),
                c,
                "description: A variable read from a dim.",
                "description: [a]",
            ),
            &["contract.yaml: description"],
        );
    }

    #[test]
    fn what_read_refuses_is_not_held_to_the_form() {
        let label = "x".repeat(81);
        let files = replace(
            tiny(),
            "t/tiny/contract.yaml",
            "label: One variable",
            &format!("label: {label}"),
        );
        assert_finds(files.clone(), &["INDEX.md: line 1", "contract.yaml: label"]);
        // With read's problem at the label, neither the contract nor the
        // index is held to it.
        let files = edit(
            files,
            "t/tiny/normalized.yaml",
            Some("outcome: invalid\nproblems: [{at: label, code: text_form}]\n"),
        );
        let files = edit(files, "t/tiny/resolved.yaml", None);
        let files = edit(
            files,
            "t/tiny/compiled.yaml",
            Some("outcome: invalid\nproblems: [{at: label, code: text_form}]\n"),
        );
        let found = findings(&files);
        assert!(found.iter().all(|f| f.starts_with("tests/")), "{found:?}");
    }

    #[test]
    fn a_contract_yaml_cant_read_is_not_held_to_the_form() {
        let files = edit(
            tiny(),
            "t/tiny/contract.yaml",
            Some("name: tiny\nname: tiny\n"),
        );
        let files = edit(
            files,
            "t/tiny/normalized.yaml",
            Some("outcome: invalid\nproblems: [{at: $case, code: yaml}]\n"),
        );
        let files = edit(files, "t/tiny/resolved.yaml", None);
        let files = edit(
            files,
            "t/tiny/compiled.yaml",
            Some("outcome: invalid\nproblems: [{at: $case, code: yaml}]\n"),
        );
        let files: Vec<_> = files
            .into_iter()
            .filter(|(p, _)| !p.contains("/tests/"))
            .collect();
        let (_s, corpus) = load(&files);
        let case = &corpus.topics[0].cases[0];
        assert!(corpus.topics[0].index.is_empty());
        let files = case.files.as_ref().unwrap();
        assert_eq!(files.case_document(), None);
    }

    #[test]
    fn a_test_breaks_the_form() {
        let t = "t/tiny/tests/fits.yaml";
        assert_finds(
            replace(tiny(), t, "name: fits", "name: fit"),
            &["tests/fits.yaml: name"],
        );
        assert_finds(
            replace(tiny(), t, "label: fits\n", ""),
            &["tests/fits.yaml: label"],
        );
        assert_finds(
            replace(tiny(), t, "label: fits\n", "label: fits\ncolour: red\n"),
            &["tests/fits.yaml: colour"],
        );
        assert_finds(
            replace(
                tiny(),
                t,
                "label: fits\n",
                "label: fits\ndescription: \"a\\tb\"\n",
            ),
            &["tests/fits.yaml: description"],
        );
        assert_finds(edit(tiny(), t, Some("[")), &["tests/fits.yaml"]);
        assert_finds(edit(tiny(), t, Some("[fits]")), &["tests/fits.yaml"]);
    }

    #[test]
    fn a_tests_index_breaks_the_form() {
        let i = "t/tiny/tests/INDEX.md";
        assert_finds(
            edit(
                tiny(),
                i,
                Some("* [fits](fits.yaml) - fits\n* [low](low.yaml) - x[0] is no dim\n"),
            ),
            &["tests/INDEX.md"],
        );
        assert_finds(
            edit(
                tiny(),
                i,
                Some(
                    "* [fits](fits.yaml) - fit\n* [low](low.yaml) - x[0] is no dim\n* [unrun](unrun.yaml) - unrun\n",
                ),
            ),
            &["tests/INDEX.md: line 1"],
        );
        assert_finds(
            edit(
                tiny(),
                i,
                Some(
                    "* [fits](fits.yaml) - fits\n* [low](low.yaml) - x[0] is no dim\n* [unrun](unrun.yaml) - unrun\n* [gone](gone.yaml) - gone\n",
                ),
            ),
            &["tests/INDEX.md: line 4"],
        );
    }

    #[test]
    fn claims_are_where_tests_run() {
        // `unrun`'s instance is refused, so it runs nowhere.
        assert_finds(
            replace(
                tiny(),
                "t/tiny/tests/unrun.yaml",
                "given: {x: [3]}\n",
                "given: {x: [3]}\nexpect: {outcome: not_run}\n",
            ),
            &["tests/unrun.yaml: expect"],
        );
        assert_finds(
            replace(
                tiny(),
                "t/tiny/tests/fits.yaml",
                "expect: {outcome: accepted, witness: {b: 3}, shapes: {x: [3], \"y\": [6]}}\n",
                "",
            ),
            &["tests/fits.yaml: expect"],
        );
        assert_finds(
            replace(
                tiny(),
                "t/tiny/tests/fits.yaml",
                "given: {x: [3]}\n",
                "given: {x: [3]}\nexcept: {L1: {outcome: accepted}}\n",
            ),
            &["tests/fits.yaml: except.L1"],
        );
        // A pinned profile where the test doesn't run.
        assert_finds(
            replace(
                tiny(),
                "t/tiny/tests/unrun.yaml",
                "given: {x: [3]}\n",
                "given: {x: [3]}\nexcept: {L0: {outcome: accepted}}\n",
            ),
            &["tests/unrun.yaml: except.L0"],
        );
        assert_finds(
            replace(
                tiny(),
                "t/tiny/tests/fits.yaml",
                "resolved: {instance: two, shapes: {x: [3]}}\n",
                "",
            ),
            &["tests/fits.yaml: resolved"],
        );
    }

    #[test]
    fn a_compiled_yaml_breaks_the_form() {
        let c = "t/tiny/compiled.yaml";
        assert_finds(
            replace(tiny(), c, "outcome: valid\n", ""),
            &["compiled.yaml: outcome"],
        );
        assert_finds(
            replace(tiny(), c, "  L0:\n", "  L9:\n"),
            &["compiled.yaml: profiles.L9"],
        );
        assert_finds(
            replace(
                tiny(),
                c,
                "    instances:\n      two",
                "    states:\n      two",
            ),
            &[
                "compiled.yaml: profiles.L0.states",
                "compiled.yaml: profiles.L0.instances",
            ],
        );
        assert_finds(
            replace(tiny(), c, "      outcome: solvable\n", ""),
            &["compiled.yaml: profiles.L0.determination"],
        );
        let later = tiny()
            .into_iter()
            .find(|(p, _)| p == c)
            .unwrap()
            .1
            .split_once("profiles:\n")
            .unwrap()
            .1
            .replace("  L0:", "  L1:");
        let files = replace(tiny(), c, "  L0:", &format!("{later}  L0:"));
        assert_finds(files, &["compiled.yaml: profiles.L0"]);
        assert_finds(
            replace(
                tiny(),
                c,
                "outcome: valid\n",
                "outcome: valid\nproblems: []\n",
            ),
            &["compiled.yaml: problems"],
        );
    }

    // The property: a case written in the corpus's layout, read and
    // assembled, gives back its case document and the result at each
    // profile it is pinned at, as the old single-document form wrote them.

    /// A name, by the name rule.
    fn word() -> impl Strategy<Value = String> {
        "[a-z][a-z0-9_]{0,6}"
    }

    /// One line of text: a label, or a description. A generated description
    /// is one line, since [`Doc::to_yaml`] writes a string's line feed in a
    /// double-quoted scalar, which YAML folds.
    fn text() -> impl Strategy<Value = String> {
        "[a-zA-Z0-9 :#,'\"\\\\é\\[\\]{}-]{1,40}"
    }

    /// A scalar of an opaque part.
    fn scalar() -> impl Strategy<Value = Doc> {
        prop_oneof![
            (-50i64..50).prop_map(|n| Doc::Num(Rat::from(n))),
            word().prop_map(Doc::Str),
            prop::sample::select(vec!["true", "null", "3/2", "a b", "", "x: y", "#c", "-"])
                .prop_map(Doc::str),
            any::<bool>().prop_map(Doc::Bool),
        ]
    }

    /// An opaque part of a document: what the loader passes through.
    fn opaque() -> impl Strategy<Value = Doc> {
        scalar().prop_recursive(3, 16, 4, |inner| {
            prop_oneof![
                prop::collection::vec(inner.clone(), 0..4).prop_map(Doc::List),
                prop::collection::btree_map(word(), inner, 0..4)
                    .prop_map(|m| Doc::Map(m.into_iter().collect())),
            ]
        })
    }

    fn unique_names(n: std::ops::Range<usize>) -> impl Strategy<Value = Vec<String>> {
        prop::collection::btree_set(word(), n).prop_map(|s| s.into_iter().collect())
    }

    /// A case in the old single-document form: its document and its result
    /// at each profile it is pinned at, with the tests' labels and whether
    /// they have an index.
    #[derive(Clone, Debug)]
    struct Old {
        name: String,
        label: String,
        contract: Doc,
        instances: Option<Vec<String>>,
        instance_values: Doc,
        tests: Vec<(String, String, Option<String>, Doc)>,
        indexed: bool,
        read_problems: bool,
        compiled: OldCompiled,
    }

    #[derive(Clone, Debug)]
    enum OldCompiled {
        Invalid(Doc),
        /// The signature, and each pin.
        Valid(Doc, Vec<OldPin>),
    }

    /// A pin: its label, determination, template, instances' outcomes, and
    /// each test's outcome where it runs.
    type OldPin = (String, Doc, Doc, Vec<(String, Doc)>, Vec<Doc>);

    const LABELS: [&str; 7] = ["L0", "L1", "L2", "L2-latent", "L3", "L5", "L5-latent"];

    fn old() -> impl Strategy<Value = Old> {
        let instances = prop::option::of(unique_names(0..3));
        (
            word(),
            text(),
            text(),
            prop::collection::vec(opaque(), 0..3),
            instances,
            unique_names(0..4),
            any::<bool>(),
            any::<bool>(),
        )
            .prop_flat_map(
                |(name, label, description, body, instances, tests, indexed, read_problems)| {
                    let names = instances.clone().unwrap_or_default();
                    let test = (text(), opaque(), any::<prop::sample::Index>());
                    let tests_n = tests.len();
                    let pins = prop::collection::vec(
                        (
                            prop::sample::select(vec![
                                "solvable",
                                "solvable",
                                "solvable",
                                "undetermined",
                                "beyond_profile",
                            ]),
                            opaque(),
                            opaque(),
                            prop::collection::vec(
                                prop::sample::select(vec![
                                    "instantiated",
                                    "instantiated",
                                    "instantiated",
                                    "refused",
                                    "invalid",
                                ]),
                                names.len(),
                            ),
                            prop::collection::vec(
                                prop::sample::select(vec![
                                    "{outcome: accepted, witness: {b: 1}, shapes: {x: [1]}}",
                                    "{outcome: rejected, failures: [{check: rule, at: rules.r}]}",
                                    "{outcome: rejected, failures: [{check: membership, at: for_some.b, value: \"3/2\"}]}",
                                ]),
                                tests_n,
                            ),
                        ),
                        1..5,
                    );
                    let compiled = prop_oneof![
                        1 => prop::collection::vec(opaque(), 0..3).prop_map(|p| (None, Some(p))),
                        4 => (opaque(), pins, prop::sample::subsequence(LABELS.to_vec(), 0..5))
                            .prop_map(|(sig, pins, labels)| (Some((sig, pins, labels)), None)),
                    ];
                    (
                        Just((name, label, description, body, instances, tests, indexed, read_problems)),
                        prop::collection::vec(test, tests_n),
                        compiled,
                        prop::collection::btree_map(word(), -5i64..5, 0..3),
                        any::<prop::sample::Index>(),
                    )
                },
            )
            .prop_map(
                |(
                    (name, label, description, body, instances, test_names, indexed, read_problems),
                    tests,
                    compiled,
                    values,
                    shuffle,
                ),
                 | {
                    let names = instances.clone().unwrap_or_default();
                    let mut contract = vec![
                        ("name".to_string(), Doc::str(&name)),
                        ("label".to_string(), Doc::str(&label)),
                        ("description".to_string(), Doc::str(description)),
                    ];
                    for (i, part) in body.into_iter().enumerate() {
                        contract.push((["for_some", "accepts", "yields"][i].to_string(), part));
                    }
                    let mut tests: Vec<(String, String, Option<String>, Doc)> = test_names
                        .into_iter()
                        .zip(tests)
                        .map(|(n, (label, given, pick))| {
                            let instance =
                                (!names.is_empty()).then(|| pick.get(&names).clone());
                            (n, label, instance, given)
                        })
                        .collect();
                    if indexed && !tests.is_empty() {
                        let k = shuffle.index(tests.len());
                        tests.rotate_left(k);
                        tests.reverse();
                    }
                    let compiled = match compiled {
                        (None, Some(problems)) => OldCompiled::Invalid(Doc::List(problems)),
                        (Some((sig, pins, labels)), _) => OldCompiled::Valid(
                            sig,
                            labels
                                .into_iter()
                                .zip(pins)
                                .map(|(label, (outcome, cases, template, inst, outs))| {
                                    let mut det = vec![("outcome".to_string(), Doc::str(outcome))];
                                    if outcome == "solvable" {
                                        det.push(("cases".to_string(), cases));
                                    }
                                    let inst = names
                                        .iter()
                                        .zip(inst)
                                        .map(|(n, o)| {
                                            (n.clone(), Doc::map([("outcome", Doc::str(o))]))
                                        })
                                        .collect();
                                    let outs = outs
                                        .into_iter()
                                        .map(|t| Doc::from_yaml(&yaml::read(t).unwrap()))
                                        .collect();
                                    (label.to_string(), Doc::Map(det), template, inst, outs)
                                })
                                .collect(),
                        ),
                        _ => unreachable!(),
                    };
                    Old {
                        name,
                        label,
                        contract: Doc::Map(contract),
                        instance_values: Doc::Map(
                            names
                                .iter()
                                .map(|n| {
                                    (
                                        n.clone(),
                                        Doc::Map(
                                            values
                                                .iter()
                                                .map(|(k, v)| (k.clone(), Doc::Num(Rat::from(*v))))
                                                .collect(),
                                        ),
                                    )
                                })
                                .collect(),
                        ),
                        instances,
                        tests,
                        indexed,
                        read_problems,
                        compiled,
                    }
                },
            )
    }

    impl Old {
        fn solvable(det: &Doc) -> bool {
            det.get("outcome").and_then(Doc::as_str) == Some("solvable")
        }

        /// Whether test `t` runs at a pin.
        fn runs(
            &self,
            det: &Doc,
            inst: &[(String, Doc)],
            t: usize,
        ) -> bool {
            Old::solvable(det)
                && match &self.tests[t].2 {
                    None => true,
                    Some(i) => inst.iter().any(|(n, o)| {
                        n == i && o.get("outcome").and_then(Doc::as_str) == Some("instantiated")
                    }),
                }
        }

        /// The old case document.
        fn case_document(&self) -> Doc {
            let mut doc = vec![("contract", self.contract.clone())];
            if self.instances.is_some() {
                doc.push(("instances", self.instance_values.clone()));
            }
            if !self.tests.is_empty() {
                doc.push((
                    "invocations",
                    Doc::Map(
                        self.tests
                            .iter()
                            .map(|(n, _, i, g)| {
                                let mut inv = vec![];
                                if let Some(i) = i {
                                    inv.push(("instance", Doc::str(i)));
                                }
                                inv.push(("shapes", g.clone()));
                                (n.clone(), Doc::map(inv))
                            })
                            .collect(),
                    ),
                ));
            }
            Doc::map(doc)
        }

        /// The old results, by label.
        fn results(&self) -> Vec<(Option<String>, Doc)> {
            match &self.compiled {
                OldCompiled::Invalid(problems) => vec![(
                    None,
                    Doc::map([
                        ("profile", profile_doc(&implemented_profile())),
                        ("outcome", Doc::str("invalid")),
                        ("problems", problems.clone()),
                    ]),
                )],
                OldCompiled::Valid(sig, pins) => pins
                    .iter()
                    .map(|(label, det, template, inst, outs)| {
                        let profile = Profile::parse_label(label).unwrap();
                        let mut doc = vec![
                            ("profile", profile_doc(&profile)),
                            ("outcome", Doc::str("valid")),
                            ("signature", sig.clone()),
                            ("determination", det.clone()),
                            ("template", template.clone()),
                        ];
                        if self.instances.is_some() {
                            doc.push(("instances", Doc::Map(inst.clone())));
                        }
                        if Old::solvable(det) && !self.tests.is_empty() {
                            doc.push((
                                "invocations",
                                Doc::Map(
                                    (0..self.tests.len())
                                        .map(|t| {
                                            let o = if self.runs(det, inst, t) {
                                                outs[t].clone()
                                            } else {
                                                not_run()
                                            };
                                            (self.tests[t].0.clone(), o)
                                        })
                                        .collect(),
                                ),
                            ));
                        }
                        (Some(label.clone()), Doc::map(doc))
                    })
                    .collect(),
            }
        }

        /// The case's folder, its files by path, in the corpus's layout.
        fn files(&self) -> Vec<(String, String)> {
            let dir = format!("t/{}", self.name);
            let mut files = vec![
                (
                    "t/INDEX.md".to_string(),
                    format!("* [{0}]({0}/) - {1}\n", self.name, self.label),
                ),
                (format!("{dir}/contract.yaml"), self.contract.to_yaml()),
            ];
            if self.instances.is_some() {
                files.push((
                    format!("{dir}/instances.yaml"),
                    self.instance_values.to_yaml(),
                ));
            }
            let problems = "outcome: invalid\nproblems: [{at: for_some, code: wrong_kind}]\n";
            let resolves = matches!(self.compiled, OldCompiled::Valid(..));
            let normalized = if !resolves && self.read_problems {
                problems
            } else {
                "contract: {}\n"
            };
            files.push((format!("{dir}/normalized.yaml"), normalized.to_string()));
            if normalized != problems {
                let resolved = if resolves {
                    "outcome: valid\nsystem: {}\n"
                } else {
                    problems
                };
                files.push((format!("{dir}/resolved.yaml"), resolved.to_string()));
            }
            let compiled = match &self.compiled {
                OldCompiled::Invalid(problems) => Doc::map([
                    ("outcome", Doc::str("invalid")),
                    ("problems", problems.clone()),
                ]),
                OldCompiled::Valid(sig, pins) => Doc::map([
                    ("outcome", Doc::str("valid")),
                    ("signature", sig.clone()),
                    (
                        "profiles",
                        Doc::map(pins.iter().map(|(label, det, template, inst, _)| {
                            let mut entry = vec![
                                ("determination", det.clone()),
                                ("template", template.clone()),
                            ];
                            if self.instances.is_some() {
                                entry.push(("instances", Doc::Map(inst.clone())));
                            }
                            (label.clone(), Doc::map(entry))
                        })),
                    ),
                ]),
            };
            files.push((format!("{dir}/compiled.yaml"), compiled.to_yaml()));
            for (t, (name, label, instance, given)) in self.tests.iter().enumerate() {
                let mut doc = vec![("name", Doc::str(name)), ("label", Doc::str(label))];
                if let Some(i) = instance {
                    doc.push(("instance", Doc::str(i)));
                }
                doc.push(("given", given.clone()));
                if resolves {
                    doc.push(("resolved", Doc::map([("shapes", given.clone())])));
                }
                if let OldCompiled::Valid(_, pins) = &self.compiled {
                    let runs: Vec<_> = pins
                        .iter()
                        .filter(|(_, det, _, inst, _)| self.runs(det, inst, t))
                        .collect();
                    if let Some((_, _, _, _, first)) = runs.first() {
                        let expect = first[t].clone();
                        let except: Vec<(String, Doc)> = runs[1..]
                            .iter()
                            .filter(|(_, _, _, _, outs)| outs[t] != expect)
                            .map(|(label, _, _, _, outs)| (label.clone(), outs[t].clone()))
                            .collect();
                        doc.push(("expect", expect));
                        if !except.is_empty() {
                            doc.push(("except", Doc::Map(except)));
                        }
                    }
                }
                files.push((format!("{dir}/tests/{name}.yaml"), Doc::map(doc).to_yaml()));
            }
            if self.indexed && !self.tests.is_empty() {
                let lines: String = self
                    .tests
                    .iter()
                    .map(|(n, l, _, _)| format!("* [{n}]({n}.yaml) - {l}\n"))
                    .collect();
                files.push((format!("{dir}/tests/INDEX.md"), lines));
            } else {
                // Without an index, the tests are in their names' order.
                assert!(self.tests.windows(2).all(|w| w[0].0 < w[1].0));
            }
            files
        }
    }

    /// A document as YAML reads it back from its text.
    fn read_back(d: &Doc) -> Doc {
        Doc::from_yaml(&yaml::read(&d.to_yaml()).unwrap())
    }

    /// The generator's coverage: of a fixed sample, enough cases are invalid,
    /// have instances, have an indexed test order, and have tests that run,
    /// don't run, and differ from `expect` at a later profile.
    #[test]
    fn the_generator_covers_the_layouts() {
        use proptest::{
            strategy::ValueTree,
            test_runner::TestRunner,
        };
        let mut runner = TestRunner::deterministic();
        let (mut invalid, mut instances, mut indexed, mut not_run, mut except) = (0, 0, 0, 0, 0);
        for _ in 0..1000 {
            let old = old().new_tree(&mut runner).unwrap().current();
            let files = old.files();
            invalid += usize::from(matches!(old.compiled, OldCompiled::Invalid(_)));
            instances += usize::from(old.instances.as_ref().is_some_and(|i| !i.is_empty()));
            indexed += usize::from(files.iter().any(|(p, _)| p.ends_with("tests/INDEX.md")));
            except += usize::from(files.iter().any(|(_, t)| t.contains("except:")));
            not_run += usize::from(
                old.results()
                    .iter()
                    .any(|(_, d)| d.to_yaml().contains("not_run")),
            );
        }
        let seen = (invalid, instances, indexed, not_run, except);
        assert!(invalid >= 100, "{seen:?}");
        assert!(instances >= 300, "{seen:?}");
        assert!(indexed >= 200, "{seen:?}");
        assert!(not_run >= 40, "{seen:?}");
        assert!(except >= 50, "{seen:?}");
        eprintln!("coverage (invalid, instances, indexed, not_run, except): {seen:?}");
    }

    proptest! {
        #[test]
        fn a_folder_assembles_the_old_documents(old in old()) {
            let (_s, corpus) = load(&old.files());
            let topic = &corpus.topics[0];
            prop_assert!(topic.index.is_empty(), "{:?}", topic.index);
            let case = &topic.cases[0];
            let files = match &case.files {
                Ok(f) => f,
                Err(f) => return Err(TestCaseError::fail(format!("{f:?}"))),
            };
            let doc = yaml::read(&old.case_document().to_yaml()).unwrap();
            prop_assert_eq!(files.case_document(), Some(doc));
            let got: Vec<(Option<String>, Doc)> = files
                .expected(&implemented_profile())
                .into_iter()
                .map(|(pin, d)| (pin.map(|p| p.label.clone()), d))
                .collect();
            let want: Vec<(Option<String>, Doc)> = old
                .results()
                .into_iter()
                .map(|(l, d)| (l, read_back(&d)))
                .collect();
            prop_assert_eq!(got, want);
        }
    }
}
