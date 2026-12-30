//! Result documents: a plain tree, written as YAML, read back, and compared by
//! structure.
//!
//! A [`Doc`] is the shape of a result document (`spec/format.md`, Results).
//! [`Doc::to_yaml`] writes one; [`Doc::from_yaml`] reads one, such as an
//! expected result of the corpus; and [`compare`] compares two by
//! structure (`spec/format.md`, Comparing results), after
//! [`Doc::without_skipped`] has left out what is for information only, what
//! starts with `x_`, and what the implementation's guarantees don't cover.

use std::{
    collections::BTreeSet,
    fmt,
};

use crate::{
    expr::{
        Expr,
        is_name,
    },
    profile::Guarantee,
    rational::Rat,
    yaml::{
        Node,
        ScalarValue,
    },
};

/// A result document, or a part of one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Doc {
    /// A map, its entries in the order written.
    Map(Vec<(String, Doc)>),
    /// A list.
    List(Vec<Doc>),
    /// A number.
    Num(Rat),
    /// A string.
    Str(String),
    /// A bool.
    Bool(bool),
    /// Null.
    Null,
}

impl Doc {
    /// A map from its entries.
    pub fn map<K: Into<String>>(entries: impl IntoIterator<Item = (K, Doc)>) -> Doc {
        Doc::Map(entries.into_iter().map(|(k, v)| (k.into(), v)).collect())
    }

    /// A string.
    pub fn str(s: impl Into<String>) -> Doc {
        Doc::Str(s.into())
    }

    /// An expression, as a result writes it (`spec/format.md`, Writing an
    /// expression): an atom is a scalar, and a term a list whose first item
    /// is its operator or relation.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     doc::Doc,
    ///     expr::{
    ///         Expr,
    ///         Rel,
    ///     },
    /// };
    ///
    /// let guard = Expr::Rel(
    ///     Rel::Lt,
    ///     Box::new(Expr::Name("k".into())),
    ///     Box::new(Expr::Num("3/2".parse().unwrap())),
    /// );
    /// assert_eq!(
    ///     Doc::List(vec![Doc::expr(&guard)]).to_yaml(),
    ///     "- [$lt, k, \"3/2\"]\n"
    /// );
    /// ```
    pub fn expr(e: &Expr) -> Doc {
        match e {
            Expr::Num(n) => Doc::Num(n.clone()),
            Expr::Name(n) => Doc::str(n.clone()),
            Expr::Op(op, args) => Doc::List(
                std::iter::once(Doc::str(op.word()))
                    .chain(args.iter().map(Doc::expr))
                    .collect(),
            ),
            Expr::Rel(rel, a, b) => {
                Doc::List(vec![Doc::str(rel.word()), Doc::expr(a), Doc::expr(b)])
            }
        }
    }

    /// The value of a map's key.
    pub fn get(
        &self,
        key: &str,
    ) -> Option<&Doc> {
        match self {
            Doc::Map(entries) => entries.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    /// The string, when it is one.
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Doc::Str(s) => Some(s),
            _ => None,
        }
    }

    /// The number this scalar holds: a number, or a string that is a number
    /// atom.
    pub fn as_number(&self) -> Option<Rat> {
        match self {
            Doc::Num(n) => Some(n.clone()),
            Doc::Str(s) => s.parse().ok(),
            _ => None,
        }
    }

    /// Reads a YAML node: integers become numbers; strings stay strings, and
    /// compare as numbers where both sides are.
    pub fn from_yaml(node: &Node) -> Doc {
        match node {
            Node::Map(entries) => Doc::Map(
                entries
                    .iter()
                    .map(|(k, v)| (k.text.clone(), Doc::from_yaml(v)))
                    .collect(),
            ),
            Node::Seq(items) => Doc::List(items.iter().map(Doc::from_yaml).collect()),
            Node::Scalar(s) => match s.value {
                ScalarValue::Int(i) => Doc::Num(Rat::from(i)),
                ScalarValue::Bool(b) => Doc::Bool(b),
                ScalarValue::Null => Doc::Null,
                ScalarValue::Str | ScalarValue::Float => Doc::Str(s.text.clone()),
            },
        }
    }

    /// The document with the parts that are never compared left out: keys
    /// starting with `x_`, the parts that are for information only (a
    /// `beyond_profile` determination's `needs` and `at`, a vacuous refusal's
    /// `at`), and the parts a missing guarantee doesn't cover: without
    /// `diagnostics`, every report, an instance's whatever its class; without
    /// `stages`, the determination's `cases`.
    ///
    /// ```
    /// use std::collections::BTreeSet;
    ///
    /// use caliper_contracts::{
    ///     doc::Doc,
    ///     yaml,
    /// };
    ///
    /// let d = Doc::from_yaml(
    ///     &yaml::read(
    ///         "outcome: invalid\nproblems: [{at: x, code: syntax}]\nx_note: hi",
    ///     )
    ///     .unwrap(),
    /// );
    /// let kept = d.without_skipped(&BTreeSet::new());
    /// assert_eq!(kept, Doc::map([("outcome", Doc::str("invalid"))]));
    /// ```
    pub fn without_skipped(
        &self,
        guarantees: &BTreeSet<Guarantee>,
    ) -> Doc {
        self.kept(
            guarantees.contains(&Guarantee::Diagnostics),
            guarantees.contains(&Guarantee::Pruning),
            false,
        )
    }

    /// The document with only the parts that are never compared left out:
    /// keys starting with `x_`, and the parts that are for information only
    /// (a `beyond_profile` determination's `needs` and `at`, a vacuous
    /// refusal's `at`). What every guarantee covers is kept, reports and the
    /// determination's `cases` among it: the reference's whole result.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     doc::Doc,
    ///     yaml,
    /// };
    ///
    /// let d = Doc::from_yaml(
    ///     &yaml::read(
    ///         "determination: {outcome: beyond_profile, needs: {level: L1, extensions: []}}\n\
    ///          template: {call: []}\nx_note: hi",
    ///     )
    ///     .unwrap(),
    /// );
    /// assert_eq!(
    ///     d.without_information().to_flow(),
    ///     "{determination: {outcome: beyond_profile}, template: {call: []}}"
    /// );
    /// ```
    pub fn without_information(&self) -> Doc {
        self.kept(true, true, true)
    }

    /// The document with what is never compared left out, and what a missing
    /// guarantee doesn't cover: `diagnostics`, `pruning` and `stages`.
    fn kept(
        &self,
        diagnostics: bool,
        pruning: bool,
        stages: bool,
    ) -> Doc {
        let Doc::Map(top) = strip_x(self) else {
            return strip_x(self);
        };
        let mut out = Vec::new();
        for (key, value) in top {
            let value = match key.as_str() {
                "problems" if !diagnostics => continue,
                "determination" => {
                    let beyond =
                        value.get("outcome").and_then(Doc::as_str) == Some("beyond_profile");
                    drop_keys(&value, |k| {
                        (beyond && (k == "needs" || k == "at"))
                            || (!diagnostics && k == "free")
                            || (!stages && k == "cases")
                    })
                }
                "template" if !pruning => match value {
                    Doc::Map(lists) => Doc::Map(
                        lists
                            .into_iter()
                            .map(|(k, list)| {
                                let list = match list {
                                    Doc::List(items) => Doc::List(
                                        items
                                            .iter()
                                            .map(|i| drop_keys(i, |k| k == "pruned"))
                                            .collect(),
                                    ),
                                    other => other,
                                };
                                (k, list)
                            })
                            .collect(),
                    ),
                    other => other,
                },
                "instances" => each_entry(&value, |inst| {
                    // The class is strict; the rest is the report, and a
                    // vacuous refusal's `at` is for information only.
                    let outcome = inst.get("outcome").and_then(Doc::as_str).unwrap_or("");
                    let vacuous = inst.get("check").and_then(Doc::as_str) == Some("vacuous");
                    drop_keys(inst, |k| match outcome {
                        "invalid" => !diagnostics && k == "problems",
                        "refused" => {
                            (vacuous && k == "at")
                                || (!diagnostics && matches!(k, "check" | "at" | "value"))
                        }
                        "unsolvable" => !diagnostics && k == "free",
                        _ => false,
                    })
                }),
                "invocations" => each_entry(&value, |inv| {
                    let rejected = inv.get("outcome").and_then(Doc::as_str) == Some("rejected");
                    drop_keys(inv, |k| {
                        rejected
                            && !diagnostics
                            && matches!(k, "failures" | "forced" | "inadmissible")
                    })
                }),
                _ => value,
            };
            out.push((key, value));
        }
        Doc::Map(out)
    }

    /// Writes the document in flow style, on one line.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     doc::Doc,
    ///     rational::Rat,
    /// };
    ///
    /// let d = Doc::map([
    ///     ("at", Doc::str("accepts.x[1]")),
    ///     ("value", Doc::Num(Rat::from(2))),
    /// ]);
    /// assert_eq!(d.to_flow(), "{at: \"accepts.x[1]\", value: 2}");
    /// ```
    pub fn to_flow(&self) -> String {
        flow(self)
    }

    /// Writes the document as YAML: maps in block style, and a map or list in
    /// flow style where it fits on its line.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     doc::Doc,
    ///     rational::Rat,
    /// };
    ///
    /// let d = Doc::map([
    ///     ("at", Doc::str("accepts.x[1]")),
    ///     ("value", Doc::Num("3/2".parse().unwrap())),
    ///     ("count", Doc::Num(Rat::from(2))),
    /// ]);
    /// assert_eq!(
    ///     d.to_yaml(),
    ///     "at: \"accepts.x[1]\"\nvalue: \"3/2\"\ncount: 2\n"
    /// );
    /// ```
    pub fn to_yaml(&self) -> String {
        let mut out = String::new();
        match self {
            Doc::Map(entries) if !entries.is_empty() => write_map(entries, 0, &mut out),
            Doc::List(items) if !items.is_empty() => write_list(items, 0, &mut out),
            other => {
                out.push_str(&flow(other));
                out.push('\n');
            }
        }
        out
    }
}

fn strip_x(d: &Doc) -> Doc {
    match d {
        Doc::Map(entries) => Doc::Map(
            entries
                .iter()
                .filter(|(k, _)| !k.starts_with("x_"))
                .map(|(k, v)| (k.clone(), strip_x(v)))
                .collect(),
        ),
        Doc::List(items) => Doc::List(items.iter().map(strip_x).collect()),
        other => other.clone(),
    }
}

fn drop_keys(
    d: &Doc,
    drop: impl Fn(&str) -> bool,
) -> Doc {
    match d {
        Doc::Map(entries) => Doc::Map(entries.iter().filter(|(k, _)| !drop(k)).cloned().collect()),
        other => other.clone(),
    }
}

fn each_entry(
    d: &Doc,
    f: impl Fn(&Doc) -> Doc,
) -> Doc {
    match d {
        Doc::Map(entries) => Doc::Map(entries.iter().map(|(k, v)| (k.clone(), f(v))).collect()),
        other => other.clone(),
    }
}

/// One step of a path into a document: a map's key, or a list's index.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Step {
    /// A map's key.
    Key(String),
    /// A list's index.
    Index(usize),
}

/// A path into a document, written as keys joined by `.`, each index as
/// `[i]`: `instances.base.check`, `problems[0].at`. The root is the empty
/// string.
///
/// ```
/// use caliper_contracts::doc::{
///     Step,
///     path_text,
/// };
///
/// let path = [
///     Step::Key("problems".into()),
///     Step::Index(0),
///     Step::Key("at".into()),
/// ];
/// assert_eq!(path_text(&path), "problems[0].at");
/// assert_eq!(path_text(&[]), "");
/// ```
pub fn path_text(path: &[Step]) -> String {
    let mut out = String::new();
    for step in path {
        match step {
            Step::Key(k) => {
                if !out.is_empty() {
                    out.push('.');
                }
                out.push_str(k);
            }
            Step::Index(i) => out.push_str(&format!("[{i}]")),
        }
    }
    out
}

/// A difference between an expected document and an actual one, at a path
/// into both: what each holds there, `None` where a map has no such key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Difference {
    /// Where the documents differ.
    pub path: Vec<Step>,
    /// What the expected document holds there.
    pub expected: Option<Doc>,
    /// What the actual document holds there.
    pub got: Option<Doc>,
}

impl fmt::Display for Difference {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        let path = path_text(&self.path);
        let here = if path.is_empty() { "(root)" } else { &path };
        match (&self.expected, &self.got) {
            (Some(x), Some(y)) => write!(f, "{here}: expected {}, got {}", flow(x), flow(y)),
            (Some(x), None) => write!(f, "{here}: missing, expected {}", flow(x)),
            (None, Some(y)) => write!(f, "{here}: unexpected {}", flow(y)),
            (None, None) => write!(f, "{here}: absent from both"),
        }
    }
}

/// Compares an expected document with an actual one by structure: maps by their
/// keys, whatever their order; lists in order; numbers by value, so `10`,
/// `"10"` and `"20/2"` are equal; everything else exactly. Gives each
/// difference, with its path into the documents: a key one side lacks, a list
/// whose lengths differ, as a whole, or a scalar.
///
/// ```
/// use caliper_contracts::{
///     doc::{
///         Doc,
///         Step,
///         differences,
///     },
///     rational::Rat,
/// };
///
/// let a = Doc::map([("v", Doc::str("20/2")), ("w", Doc::str("int"))]);
/// let b = Doc::map([("w", Doc::str("rat")), ("v", Doc::Num(Rat::from(10)))]);
/// let diffs = differences(&a, &b);
/// assert_eq!(diffs.len(), 1);
/// assert_eq!(diffs[0].path, [Step::Key("w".into())]);
/// assert_eq!(diffs[0].got, Some(Doc::str("rat")));
/// ```
pub fn differences(
    expected: &Doc,
    actual: &Doc,
) -> Vec<Difference> {
    let mut diffs = Vec::new();
    differences_at(&mut Vec::new(), expected, actual, &mut diffs);
    diffs
}

/// Compares an expected document with an actual one by structure, as
/// [`differences`] does, and writes each difference on a line.
///
/// ```
/// use caliper_contracts::{
///     doc::{
///         Doc,
///         compare,
///     },
///     rational::Rat,
/// };
///
/// let a = Doc::map([("v", Doc::str("20/2")), ("w", Doc::str("int"))]);
/// let b = Doc::map([("w", Doc::str("int")), ("v", Doc::Num(Rat::from(10)))]);
/// assert!(compare(&a, &b).is_empty());
/// let c = Doc::map([("w", Doc::str("rat")), ("v", Doc::Num(Rat::from(10)))]);
/// assert_eq!(compare(&a, &c), ["w: expected int, got rat"]);
/// ```
pub fn compare(
    expected: &Doc,
    actual: &Doc,
) -> Vec<String> {
    differences(expected, actual)
        .iter()
        .map(ToString::to_string)
        .collect()
}

fn differences_at(
    path: &mut Vec<Step>,
    expected: &Doc,
    actual: &Doc,
    diffs: &mut Vec<Difference>,
) {
    fn differ(
        diffs: &mut Vec<Difference>,
        path: &[Step],
        x: Option<&Doc>,
        y: Option<&Doc>,
    ) {
        diffs.push(Difference {
            path: path.to_vec(),
            expected: x.cloned(),
            got: y.cloned(),
        })
    }
    match (expected, actual) {
        (Doc::Map(e), Doc::Map(a)) => {
            let keys: BTreeSet<&str> = e.iter().chain(a.iter()).map(|(k, _)| k.as_str()).collect();
            for k in keys {
                path.push(Step::Key(k.to_string()));
                match (expected.get(k), actual.get(k)) {
                    (Some(x), Some(y)) => differences_at(path, x, y, diffs),
                    (x, y) => differ(diffs, path, x, y),
                }
                path.pop();
            }
        }
        (Doc::List(e), Doc::List(a)) => {
            if e.len() != a.len() {
                differ(diffs, path, Some(expected), Some(actual));
            } else {
                for (i, (x, y)) in e.iter().zip(a).enumerate() {
                    path.push(Step::Index(i));
                    differences_at(path, x, y, diffs);
                    path.pop();
                }
            }
        }
        (x, y) => {
            let same = match (x.as_number(), y.as_number()) {
                (Some(p), Some(q)) => p == q,
                _ => x == y,
            };
            if !same {
                differ(diffs, path, Some(x), Some(y));
            }
        }
    }
}

/// The width a flow collection may take on its line.
const WIDTH: usize = 110;

fn write_map(
    entries: &[(String, Doc)],
    indent: usize,
    out: &mut String,
) {
    let pad = " ".repeat(indent);
    for (k, v) in entries {
        let key = scalar_text(&Doc::Str(k.clone()));
        let inline = flow(v);
        let nested =
            matches!(v, Doc::Map(m) if !m.is_empty()) || matches!(v, Doc::List(l) if !l.is_empty());
        if !nested || indent + key.len() + 2 + inline.len() <= WIDTH && !has_nested_collections(v) {
            out.push_str(&format!("{pad}{key}: {inline}\n"));
        } else {
            out.push_str(&format!("{pad}{key}:\n"));
            match v {
                Doc::Map(m) => write_map(m, indent + 2, out),
                Doc::List(l) => write_list(l, indent + 2, out),
                _ => unreachable!("only collections nest"),
            }
        }
    }
}

fn write_list(
    items: &[Doc],
    indent: usize,
    out: &mut String,
) {
    let pad = " ".repeat(indent);
    for item in items {
        let inline = flow(item);
        if indent + 2 + inline.len() <= WIDTH {
            out.push_str(&format!("{pad}- {inline}\n"));
        } else {
            match item {
                Doc::Map(m) if !m.is_empty() => {
                    let mut inner = String::new();
                    write_map(m, indent + 2, &mut inner);
                    out.push_str(&format!("{pad}- {}", &inner[indent + 2..]));
                }
                Doc::List(l) if !l.is_empty() => {
                    out.push_str(&format!("{pad}-\n"));
                    write_list(l, indent + 2, out);
                }
                _ => out.push_str(&format!("{pad}- {inline}\n")),
            }
        }
    }
}

/// Whether a value holds a map whose values are themselves maps or lists of
/// maps: written in block style.
fn has_nested_collections(d: &Doc) -> bool {
    match d {
        Doc::Map(entries) => entries.iter().any(|(_, v)| match v {
            Doc::Map(m) => m
                .iter()
                .any(|(_, x)| matches!(x, Doc::Map(_) | Doc::List(_))),
            Doc::List(l) => l.iter().any(|x| matches!(x, Doc::Map(_))),
            _ => false,
        }),
        Doc::List(items) => items.iter().any(|x| matches!(x, Doc::List(_))),
        _ => false,
    }
}

/// A document in flow style, on one line.
fn flow(d: &Doc) -> String {
    match d {
        Doc::Map(entries) => {
            let inner: Vec<String> = entries
                .iter()
                .map(|(k, v)| format!("{}: {}", scalar_text(&Doc::Str(k.clone())), flow(v)))
                .collect();
            format!("{{{}}}", inner.join(", "))
        }
        Doc::List(items) => {
            let inner: Vec<String> = items.iter().map(flow).collect();
            format!("[{}]", inner.join(", "))
        }
        scalar => scalar_text(scalar),
    }
}

/// A scalar as YAML text: a number plain when it is an integer within the YAML
/// limit, otherwise quoted; a string plain when YAML reads it back as the same
/// string, otherwise quoted.
fn scalar_text(d: &Doc) -> String {
    match d {
        Doc::Num(n) => match n.to_yaml_int() {
            Some(i) => i.to_string(),
            None => quote(&n.to_string()),
        },
        Doc::Str(s) => {
            let plain_word =
                is_name(s) || (s.starts_with('$') && is_name(&s[1..].replace('.', "_")));
            let path = !s.is_empty()
                && s.chars()
                    .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.')
                && s.chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
            let special = matches!(
                s.to_ascii_lowercase().as_str(),
                "true" | "false" | "null" | "yes" | "no" | "on" | "off" | "y" | "n" | "~"
            );
            if (plain_word || path) && !special {
                s.clone()
            } else {
                quote(s)
            }
        }
        Doc::Bool(b) => b.to_string(),
        Doc::Null => "null".to_string(),
        Doc::Map(_) | Doc::List(_) => flow(d),
    }
}

fn quote(s: &str) -> String {
    let escaped = s.replace('\\', "\\\\").replace('"', "\\\"");
    format!("\"{escaped}\"")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::yaml;

    fn reads_back(d: &Doc) {
        let text = d.to_yaml();
        let back = Doc::from_yaml(&yaml::read(&text).unwrap_or_else(|e| panic!("{e}\n{text}")));
        assert!(compare(d, &back).is_empty(), "{text}");
    }

    #[test]
    fn written_documents_read_back() {
        let item = |at: &str| {
            Doc::map([
                ("at", Doc::str(at)),
                (
                    "membership",
                    Doc::map([("domain", Doc::str("int")), ("ge", Doc::Num(Rat::from(1)))]),
                ),
                (
                    "when",
                    Doc::List(vec![Doc::List(vec![
                        Doc::str("$lt"),
                        Doc::List(vec![
                            Doc::str("$mul"),
                            Doc::str("k"),
                            Doc::Num(Rat::from(2)),
                        ]),
                        Doc::Num("3/2".parse().unwrap()),
                    ])]),
                ),
                ("pruned", Doc::Bool(true)),
            ])
        };
        let d = Doc::map([
            (
                "profile",
                Doc::map([("level", Doc::str("L0")), ("extensions", Doc::List(vec![]))]),
            ),
            ("outcome", Doc::str("valid")),
            (
                "problems",
                Doc::List(vec![Doc::map([
                    ("at", Doc::str("$case")),
                    ("code", Doc::str("yaml")),
                ])]),
            ),
            (
                "template",
                Doc::map([
                    (
                        "implied",
                        Doc::List(
                            (0..5)
                                .map(|i| item(&format!("yields.y[{i}].$mul[{i}].$if[1]")))
                                .collect(),
                        ),
                    ),
                    ("call", Doc::List(vec![])),
                ]),
            ),
            (
                "words",
                Doc::List(vec![
                    Doc::str("off"),
                    Doc::str("n"),
                    Doc::str("$values.tile"),
                    Doc::str("$accept.x[0]"),
                    Doc::str("$case.contract"),
                    Doc::str(""),
                ]),
            ),
            (
                "numbers",
                Doc::List(vec![
                    Doc::Num("-3/2".parse().unwrap()),
                    Doc::Num("9007199254740993".parse().unwrap()),
                ]),
            ),
            ("null", Doc::Null),
        ]);
        reads_back(&d);
    }

    #[test]
    fn skipped_parts() {
        let d = Doc::from_yaml(
            &yaml::read(
                "
determination: {outcome: beyond_profile, needs: {level: L1, extensions: []}, at: for_some.d}
template:
  implied: [{at: a, membership: {domain: int}, pruned: true}]
instances:
  v: {outcome: refused, check: vacuous, at: \"rules.r.$eq[0]\"}
  r: {outcome: refused, check: rule, at: rules.r}
  i: {outcome: invalid, problems: [{at: $case.instances.i, code: given_mismatch}]}
  u: {outcome: unsolvable, free: [h]}
invocations:
  j: {outcome: rejected, failures: [{check: rule, at: x}]}
",
            )
            .unwrap(),
        );
        let none = d.without_skipped(&BTreeSet::new());
        let expected = Doc::from_yaml(
            &yaml::read(
                "
determination: {outcome: beyond_profile}
template:
  implied: [{at: a, membership: {domain: int}}]
instances:
  v: {outcome: refused}
  r: {outcome: refused}
  i: {outcome: invalid}
  u: {outcome: unsolvable}
invocations:
  j: {outcome: rejected}
",
            )
            .unwrap(),
        );
        assert_eq!(compare(&expected, &none), Vec::<String>::new());
        let all: BTreeSet<Guarantee> = [Guarantee::Diagnostics, Guarantee::Pruning].into();
        let full = d.without_skipped(&all);
        assert!(
            full.get("invocations")
                .unwrap()
                .get("j")
                .unwrap()
                .get("failures")
                .is_some()
        );
        assert!(full.get("determination").unwrap().get("at").is_none());
        let instances = full.get("instances").unwrap();
        let v = instances.get("v").unwrap();
        assert!(v.get("check").is_some() && v.get("at").is_none());
        assert!(instances.get("i").unwrap().get("problems").is_some());
        assert!(instances.get("u").unwrap().get("free").is_some());
    }
}
