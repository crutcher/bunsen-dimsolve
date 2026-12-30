//! Stage 1, read: from a case's text to its [`Case`] tree.
//!
//! Read applies the YAML rules ([`yaml`](crate::yaml::read)), then checks every position of the case
//! (`spec/format.md`, Reading a case): maps and lists, their keys, numbers,
//! names, text, words and expressions. It reports `yaml`, `wrong_kind`,
//! `unknown_key`, `missing_key`, `syntax`, `not_a_number`, `reserved_name`,
//! `text_form`, `arity`, and `bound` for a number written past the bound, and
//! looks no further into a position that has a problem. `yaml` is reported
//! alone, at `$case`.

use crate::{
    case::{
        Case,
        Contract,
        Description,
        Entry,
        ExcludedDecl,
        Instance,
        Invocation,
        Label,
        LetDecl,
        Located,
        MembershipDecl,
        RequireDecl,
        TextFormError,
    },
    expr::{
        self,
        Expr,
        is_name,
        is_reserved,
    },
    path::Path,
    problem::{
        ProblemCode,
        Problems,
    },
    rational::Rat,
    yaml::{
        self,
        Node,
        Scalar,
        ScalarValue,
    },
};

/// Reads a case document.
///
/// # Errors
///
/// The case's problems, when it has any.
///
/// ```
/// use caliper_contracts::read::read_case;
///
/// let case = read_case(
///     "contract: {for_some: {h: {domain: int}}, accepts: {a: [h]}}",
/// )
/// .unwrap();
/// assert_eq!(case.contract.accepts[0].name, "a");
///
/// let problems = read_case(
///     "contract: {for_some: {h: [int]}, accepts: {a: [[$neg, h, h]]}}",
/// )
/// .unwrap_err();
/// let found: Vec<String> = problems
///     .iter()
///     .map(|p| format!("{} {}", p.at, p.code))
///     .collect();
/// assert_eq!(found, ["accepts.a[0] arity", "for_some.h wrong_kind"]);
/// ```
pub fn read_case(text: &str) -> Result<Case, Problems> {
    match yaml::read(text) {
        Ok(node) => read_case_node(&node),
        Err(_) => Err(unreadable()),
    }
}

/// Reads a case document already read as YAML: the checks of every position
/// that [`read_case`] makes after the YAML rules.
///
/// # Errors
///
/// The case's problems, when it has any.
///
/// ```
/// use caliper_contracts::{
///     read::{
///         read_case,
///         read_case_node,
///     },
///     yaml,
/// };
///
/// let text = "contract: {for_some: {h: {domain: int}}, accepts: {a: [h]}}";
/// let node = yaml::read(text).unwrap();
/// assert_eq!(read_case_node(&node), read_case(text));
/// ```
pub fn read_case_node(node: &Node) -> Result<Case, Problems> {
    let mut reader = Reader::default();
    let case = reader.case(node);
    match case {
        Some(case) if reader.problems.is_empty() => Ok(case),
        _ => Err(reader.problems),
    }
}

/// The problems of a case document that can't be read as YAML: `yaml`, alone,
/// at `$case`.
///
/// ```
/// use caliper_contracts::read::{
///     read_case,
///     unreadable,
/// };
///
/// assert_eq!(read_case("a: 1\na: 2"), Err(unreadable()));
/// ```
pub fn unreadable() -> Problems {
    let mut problems = Problems::default();
    problems.add(Path::case(), ProblemCode::Yaml);
    problems
}

/// The keys of a membership.
const MEMBERSHIP_KEYS: [&str; 9] = [
    "domain", "ge", "gt", "le", "lt", "ne", "mod", "rem", "witness",
];

#[derive(Default)]
struct Reader {
    problems: Problems,
}

impl Reader {
    fn problem(
        &mut self,
        at: &Path,
        code: ProblemCode,
    ) {
        self.problems.add(at.clone(), code);
    }

    /// A map with fixed keys: reports each key it doesn't allow, and each
    /// required key absent.
    fn fields<'n>(
        &mut self,
        node: &'n Node,
        at: &Path,
        allowed: &[&str],
        required: &[&str],
    ) -> Option<Vec<(&'n str, Path, &'n Node)>> {
        let Node::Map(entries) = node else {
            self.problem(at, ProblemCode::WrongKind);
            return None;
        };
        let mut out = Vec::new();
        for (key, value) in entries {
            let path = at.key(&key.text);
            match key.as_str().filter(|k| allowed.contains(k)) {
                Some(k) => out.push((k, path, value)),
                None => self.problem(&path, ProblemCode::UnknownKey),
            }
        }
        for r in required {
            if !out.iter().any(|(k, _, _)| k == r) {
                self.problem(&at.key(r), ProblemCode::MissingKey);
            }
        }
        Some(out)
    }

    /// A map keyed by names: each key is checked as a name position.
    fn named<'n>(
        &mut self,
        node: &'n Node,
        at: &Path,
    ) -> Option<Vec<(Option<String>, Path, &'n Node)>> {
        let Node::Map(entries) = node else {
            self.problem(at, ProblemCode::WrongKind);
            return None;
        };
        Some(
            entries
                .iter()
                .map(|(key, value)| {
                    let path = at.key(&key.text);
                    let name = self.name_scalar(key, &path);
                    (name, path, value)
                })
                .collect(),
        )
    }

    /// A name position: a string that is a `name`, and not reserved.
    fn name_scalar(
        &mut self,
        scalar: &Scalar,
        at: &Path,
    ) -> Option<String> {
        match scalar.value {
            ScalarValue::Str if is_name(&scalar.text) => {
                if is_reserved(&scalar.text) {
                    self.problem(at, ProblemCode::ReservedName);
                    None
                } else {
                    Some(scalar.text.clone())
                }
            }
            ScalarValue::Bool(_) | ScalarValue::Null => {
                self.problem(at, ProblemCode::ReservedName);
                None
            }
            _ => {
                self.problem(at, ProblemCode::Syntax);
                None
            }
        }
    }

    fn name_value(
        &mut self,
        node: &Node,
        at: &Path,
    ) -> Option<String> {
        match node {
            Node::Scalar(s) => self.name_scalar(s, at),
            _ => {
                self.problem(at, ProblemCode::Syntax);
                None
            }
        }
    }

    /// A text position: a scalar that the core schema reads as a string,
    /// kept when `make` accepts it; else `wrong_kind`, or `text_form`.
    fn text<T>(
        &mut self,
        node: &Node,
        at: &Path,
        make: fn(&str) -> Result<T, TextFormError>,
    ) -> Option<Located<T>> {
        let Node::Scalar(Scalar {
            value: ScalarValue::Str,
            text,
        }) = node
        else {
            self.problem(at, ProblemCode::WrongKind);
            return None;
        };
        match make(text) {
            Ok(value) => Some(Located {
                at: at.clone(),
                value,
            }),
            Err(_) => {
                self.problem(at, ProblemCode::TextForm);
                None
            }
        }
    }

    /// A number position: a YAML integer, or a number atom in a string,
    /// within the bound once reduced.
    fn number(
        &mut self,
        node: &Node,
        at: &Path,
    ) -> Option<Rat> {
        let n: Option<Rat> = match node {
            Node::Scalar(Scalar {
                value: ScalarValue::Int(i),
                ..
            }) => Some(Rat::from(*i)),
            Node::Scalar(Scalar {
                value: ScalarValue::Str,
                text,
            }) => text.parse().ok(),
            _ => None,
        };
        match n {
            None => {
                self.problem(at, ProblemCode::NotANumber);
                None
            }
            Some(n) if !n.is_bounded() => {
                self.problem(at, ProblemCode::Bound);
                None
            }
            Some(n) => Some(n),
        }
    }

    /// An expression position: an atom or a term ([`expr::read`]).
    fn expr(
        &mut self,
        node: &Node,
        at: &Path,
    ) -> Option<Expr> {
        match expr::read(node, at) {
            Ok(e) => Some(e),
            Err(ps) => {
                self.problems.extend(ps);
                None
            }
        }
    }

    fn located_expr(
        &mut self,
        node: &Node,
        at: &Path,
    ) -> Option<Located<Expr>> {
        self.expr(node, at).map(|value| Located {
            at: at.clone(),
            value,
        })
    }

    fn list<'n>(
        &mut self,
        node: &'n Node,
        at: &Path,
    ) -> Option<&'n [Node]> {
        match node {
            Node::Seq(items) => Some(items),
            _ => {
                self.problem(at, ProblemCode::WrongKind);
                None
            }
        }
    }

    fn case(
        &mut self,
        node: &Node,
    ) -> Option<Case> {
        let root = Path::case();
        let fields = self.fields(
            node,
            &root,
            &["contract", "instances", "invocations"],
            &["contract"],
        )?;
        let mut contract = None;
        let mut instances = None;
        let mut invocations = Some(Vec::new());
        for (key, at, value) in fields {
            match key {
                "contract" => contract = self.contract(value, &at),
                "instances" => instances = Some(self.instances(value, &at)),
                _ => invocations = self.invocations(value, &at),
            }
        }
        Some(Case {
            contract: contract?,
            instances: match instances {
                None => None,
                Some(i) => Some(i?),
            },
            invocations: invocations?,
        })
    }

    fn contract(
        &mut self,
        node: &Node,
        at: &Path,
    ) -> Option<Contract> {
        let fields = self.fields(
            node,
            at,
            &[
                "name",
                "label",
                "description",
                "params",
                "for_some",
                "let",
                "rules",
                "requires",
                "accepts",
                "yields",
            ],
            &["for_some"],
        )?;
        let mut ok = true;
        let mut c = Contract::default();
        let mut shapes_known = true;
        for (key, path, value) in fields {
            match key {
                "name" => match self.name_value(value, &path) {
                    Some(name) => {
                        c.name = Some(Located {
                            at: path,
                            value: name,
                        })
                    }
                    None => ok = false,
                },
                "label" => match self.text(value, &path, Label::try_new) {
                    Some(l) => c.label = Some(l),
                    None => ok = false,
                },
                "description" => match self.text(value, &path, Description::try_new) {
                    Some(d) => c.description = Some(d),
                    None => ok = false,
                },
                "params" => match self.memberships(value, &path) {
                    Some(p) => c.params = Some(p),
                    None => ok = false,
                },
                "for_some" => match self.memberships(value, &path) {
                    Some(v) => c.for_some = v,
                    None => ok = false,
                },
                "let" => match self.lets(value, &path) {
                    Some(l) => c.lets = l,
                    None => ok = false,
                },
                "rules" => match self.rules(value, &path) {
                    Some(r) => c.rules = r,
                    None => ok = false,
                },
                "requires" => match self.requires(value, &path) {
                    Some(r) => c.requires = r,
                    None => ok = false,
                },
                "accepts" => match self.shapes(value, &path) {
                    Some(s) => c.accepts = s,
                    None => {
                        ok = false;
                        shapes_known = false;
                    }
                },
                _ => match self.shapes(value, &path) {
                    Some(s) => c.yields = s,
                    None => {
                        ok = false;
                        shapes_known = false;
                    }
                },
            }
        }
        if shapes_known && c.accepts.is_empty() && c.yields.is_empty() {
            self.problem(&at.key("accepts"), ProblemCode::MissingKey);
            ok = false;
        }
        ok.then_some(c)
    }

    /// A map from names to memberships: `params` or `for_some`.
    fn memberships(
        &mut self,
        node: &Node,
        at: &Path,
    ) -> Option<Vec<Entry<MembershipDecl>>> {
        let entries = self.named(node, at)?;
        let mut out = Some(Vec::new());
        for (name, path, value) in entries {
            let m = self
                .fields(value, &path, &MEMBERSHIP_KEYS, &["domain"])
                .and_then(|fields| self.membership(fields));
            match (name, m, out.as_mut()) {
                (Some(name), Some(value), Some(out)) => out.push(Entry {
                    name,
                    at: path,
                    value,
                }),
                _ => out = None,
            }
        }
        out
    }

    /// A membership's keys, from fields already checked against the keys
    /// allowed. Other fields are ignored.
    fn membership(
        &mut self,
        fields: Vec<(&str, Path, &Node)>,
    ) -> Option<MembershipDecl> {
        let mut m = MembershipDecl::default();
        let mut ok = true;
        for (key, at, value) in fields {
            let number = |reader: &mut Reader| {
                reader.number(value, &at).map(|n| Located {
                    at: at.clone(),
                    value: n,
                })
            };
            let slot = match key {
                "domain" | "witness" => {
                    match value {
                        Node::Scalar(s) if s.value == ScalarValue::Str => {
                            let word = Some(Located {
                                at: at.clone(),
                                value: s.text.clone(),
                            });
                            if key == "domain" {
                                m.domain = word;
                            } else {
                                m.witness = word;
                            }
                        }
                        _ => {
                            self.problem(&at, ProblemCode::WrongKind);
                            ok = false;
                        }
                    }
                    continue;
                }
                "ne" => {
                    // A number, or a list whose items are number positions.
                    let ne = match value {
                        Node::Seq(items) => {
                            let values: Vec<Option<Rat>> = items
                                .iter()
                                .enumerate()
                                .map(|(i, item)| self.number(item, &at.index(i)))
                                .collect();
                            values
                                .into_iter()
                                .collect::<Option<Vec<Rat>>>()
                                .map(ExcludedDecl::List)
                        }
                        _ => self.number(value, &at).map(ExcludedDecl::One),
                    };
                    match ne {
                        Some(value) => {
                            m.ne = Some(Located {
                                at: at.clone(),
                                value,
                            })
                        }
                        None => ok = false,
                    }
                    continue;
                }
                "ge" => &mut m.ge,
                "gt" => &mut m.gt,
                "le" => &mut m.le,
                "lt" => &mut m.lt,
                "mod" => &mut m.modulus,
                "rem" => &mut m.rem,
                _ => continue,
            };
            match number(self) {
                Some(n) => *slot = Some(n),
                None => ok = false,
            }
        }
        ok.then_some(m)
    }

    fn lets(
        &mut self,
        node: &Node,
        at: &Path,
    ) -> Option<Vec<Entry<LetDecl>>> {
        let entries = self.named(node, at)?;
        let mut out = Some(Vec::new());
        for (name, path, value) in entries {
            let decl = match value {
                Node::Map(_) => {
                    let mut allowed = vec!["be"];
                    allowed.extend(MEMBERSHIP_KEYS);
                    self.fields(value, &path, &allowed, &["be", "domain"])
                        .and_then(|fields| {
                            let be = fields
                                .iter()
                                .find(|(k, _, _)| *k == "be")
                                .map(|(_, p, v)| (p.clone(), *v));
                            let be = match be {
                                Some((p, v)) => self.located_expr(v, &p),
                                None => None,
                            };
                            let membership = self.membership(fields);
                            Some(LetDecl {
                                be: be?,
                                membership: Some(membership?),
                            })
                        })
                }
                _ => self.located_expr(value, &path).map(|be| LetDecl {
                    be,
                    membership: None,
                }),
            };
            match (name, decl, out.as_mut()) {
                (Some(name), Some(value), Some(out)) => out.push(Entry {
                    name,
                    at: path,
                    value,
                }),
                _ => out = None,
            }
        }
        out
    }

    fn rules(
        &mut self,
        node: &Node,
        at: &Path,
    ) -> Option<Vec<Entry<Expr>>> {
        let entries = self.named(node, at)?;
        let mut out = Some(Vec::new());
        for (name, path, value) in entries {
            let e = self.expr(value, &path);
            match (name, e, out.as_mut()) {
                (Some(name), Some(value), Some(out)) => out.push(Entry {
                    name,
                    at: path,
                    value,
                }),
                _ => out = None,
            }
        }
        out
    }

    fn requires(
        &mut self,
        node: &Node,
        at: &Path,
    ) -> Option<Vec<Entry<RequireDecl>>> {
        let entries = self.named(node, at)?;
        let mut out = Some(Vec::new());
        for (name, path, value) in entries {
            let mut allowed = vec!["term", "when"];
            allowed.extend(MEMBERSHIP_KEYS);
            let decl = self
                .fields(value, &path, &allowed, &["term", "domain"])
                .and_then(|fields| {
                    let mut term = None;
                    let mut when = Some(Vec::new());
                    for (key, p, v) in &fields {
                        match *key {
                            "term" => term = self.located_expr(v, p),
                            "when" => {
                                when = self.list(v, p).and_then(|items| {
                                    let guards: Vec<_> = items
                                        .iter()
                                        .enumerate()
                                        .map(|(i, g)| self.located_expr(g, &p.index(i)))
                                        .collect();
                                    guards.into_iter().collect()
                                })
                            }
                            _ => {}
                        }
                    }
                    let membership = self.membership(fields);
                    Some(RequireDecl {
                        term: term?,
                        when: when?,
                        membership: membership?,
                    })
                });
            match (name, decl, out.as_mut()) {
                (Some(name), Some(value), Some(out)) => out.push(Entry {
                    name,
                    at: path,
                    value,
                }),
                _ => out = None,
            }
        }
        out
    }

    fn shapes(
        &mut self,
        node: &Node,
        at: &Path,
    ) -> Option<Vec<Entry<Vec<Located<Expr>>>>> {
        let entries = self.named(node, at)?;
        let mut out = Some(Vec::new());
        for (name, path, value) in entries {
            let dims = self.list(value, &path).and_then(|items| {
                let dims: Vec<_> = items
                    .iter()
                    .enumerate()
                    .map(|(i, d)| self.located_expr(d, &path.index(i)))
                    .collect();
                dims.into_iter().collect::<Option<Vec<_>>>()
            });
            match (name, dims, out.as_mut()) {
                (Some(name), Some(value), Some(out)) => out.push(Entry {
                    name,
                    at: path,
                    value,
                }),
                _ => out = None,
            }
        }
        out
    }

    /// The instances. A named instance's values are read on their own, and
    /// their problems are the instance's, not the case's; an entry whose key
    /// is not a name is no instance, and every problem in it is the case's.
    fn instances(
        &mut self,
        node: &Node,
        at: &Path,
    ) -> Option<Vec<Entry<Instance>>> {
        let entries = self.named(node, at)?;
        let mut out = Some(Vec::new());
        for (name, path, value) in entries {
            match name {
                Some(name) => {
                    let mut own = Reader::default();
                    let values = own.instance_values(value, &path);
                    let values = match values {
                        Some(values) if own.problems.is_empty() => Ok(values),
                        _ => Err(own.problems),
                    };
                    if let Some(out) = out.as_mut() {
                        out.push(Entry {
                            name,
                            at: path,
                            value: Instance { values },
                        });
                    }
                }
                None => {
                    self.instance_values(value, &path);
                    out = None;
                }
            }
        }
        out
    }

    /// An instance's values: a map from names to numbers.
    fn instance_values(
        &mut self,
        node: &Node,
        at: &Path,
    ) -> Option<Vec<Entry<Rat>>> {
        let vals: Vec<_> = self
            .named(node, at)?
            .into_iter()
            .map(|(n, p, v)| {
                let num = self.number(v, &p);
                Some(Entry {
                    name: n?,
                    at: p,
                    value: num?,
                })
            })
            .collect();
        vals.into_iter().collect()
    }

    fn invocations(
        &mut self,
        node: &Node,
        at: &Path,
    ) -> Option<Vec<Entry<Invocation>>> {
        let entries = self.named(node, at)?;
        let mut out = Some(Vec::new());
        for (name, path, value) in entries {
            let inv = self
                .fields(value, &path, &["instance", "shapes"], &[])
                .and_then(|fields| {
                    let mut instance = Some(None);
                    let mut shapes = Some(Vec::new());
                    for (key, p, v) in fields {
                        if key == "instance" {
                            instance = self
                                .name_value(v, &p)
                                .map(|value| Some(Located { at: p, value }));
                        } else {
                            shapes = self.given_shapes(v, &p);
                        }
                    }
                    Some(Invocation {
                        instance: instance?,
                        shapes: shapes?,
                    })
                });
            match (name, inv, out.as_mut()) {
                (Some(name), Some(value), Some(out)) => out.push(Entry {
                    name,
                    at: path,
                    value,
                }),
                _ => out = None,
            }
        }
        out
    }

    fn given_shapes(
        &mut self,
        node: &Node,
        at: &Path,
    ) -> Option<Vec<Entry<Vec<Rat>>>> {
        let entries = self.named(node, at)?;
        let mut out = Some(Vec::new());
        for (name, path, value) in entries {
            let dims = self.list(value, &path).and_then(|items| {
                let dims: Vec<_> = items
                    .iter()
                    .enumerate()
                    .map(|(i, d)| self.number(d, &path.index(i)))
                    .collect();
                dims.into_iter().collect::<Option<Vec<_>>>()
            });
            match (name, dims, out.as_mut()) {
                (Some(name), Some(value), Some(out)) => out.push(Entry {
                    name,
                    at: path,
                    value,
                }),
                _ => out = None,
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn problems(text: &str) -> Vec<String> {
        match read_case(text) {
            Ok(_) => vec![],
            Err(ps) => ps.iter().map(|p| format!("{} {}", p.at, p.code)).collect(),
        }
    }

    #[test]
    fn a_yaml_problem_is_reported_alone() {
        assert_eq!(
            problems("contract: {accepts: {a: [h]}, accepts: {b: [h]}, colour: red}"),
            ["$case yaml"]
        );
        assert_eq!(problems("a: [1"), ["$case yaml"]);
        assert_eq!(problems("a: 9007199254740992"), ["$case yaml"]);
    }

    #[test]
    fn the_root_and_the_contract() {
        assert_eq!(problems("[]"), ["$case wrong_kind"]);
        assert_eq!(problems(""), ["$case wrong_kind"]);
        assert_eq!(problems("{}"), ["$case.contract missing_key"]);
        assert_eq!(problems("contract: [1]"), ["$case.contract wrong_kind"]);
        assert_eq!(
            problems("contract: {for_some: {}, yields: {y: [1]}}\ncolour: red"),
            ["$case.colour unknown_key"]
        );
        assert_eq!(
            problems("contract: {for_some: {}}"),
            ["accepts missing_key"]
        );
        assert_eq!(
            problems("contract: {accepts: {a: [1]}, extra: 1}"),
            ["extra unknown_key", "for_some missing_key"]
        );
    }

    #[test]
    fn positions() {
        let text = "
contract:
  params:
    k: {domain: int, ge: two, le: 1.5, ne: 007}
  for_some:
    h: {domain: 3, witness: 1}
    true: {domain: int}
    1x: {domain: int}
  let:
    s: [h]
    s2: 1.5
    t: {be: h, domain: int, colour: red}
    u: {domain: int}
  rules:
    r: 1.5
  requires:
    q: {term: h, when: [$eq, h, 1], domain: int}
    q2: {term: h, when: h, domain: int}
  accepts:
    a: [h, true, ~, {x: 1}]
instances:
  i: {k: x}
invocations:
  v: {instance: 1, shapes: {a: [1, 1.5]}}
";
        assert_eq!(
            problems(text),
            [
                "$case.invocations.v.instance syntax",
                "$case.invocations.v.shapes.a[1] not_a_number",
                "accepts.a[1] reserved_name",
                "accepts.a[2] reserved_name",
                "accepts.a[3] wrong_kind",
                "for_some.1x syntax",
                "for_some.h.domain wrong_kind",
                "for_some.h.witness wrong_kind",
                "for_some.true reserved_name",
                "let.s syntax",
                "let.s2 syntax",
                "let.t.colour unknown_key",
                "let.u.be missing_key",
                "params.k.ge not_a_number",
                "params.k.le not_a_number",
                "requires.q.when[0] syntax",
                "requires.q2.when wrong_kind",
                "rules.r syntax",
            ]
        );
    }

    #[test]
    fn word_positions_and_let_maps() {
        assert_eq!(
            problems(
                "
contract:
  for_some: {a: {domain: int, witness: false}, b: {domain: true}, c: {domain: int, witness: [x]}}
  let: {s: {be: [$mul, a, 2]}}
  accepts: {x: [a, b]}
"
            ),
            [
                "for_some.a.witness wrong_kind",
                "for_some.b.domain wrong_kind",
                "for_some.c.witness wrong_kind",
                "let.s.domain missing_key",
            ]
        );
    }

    #[test]
    fn every_term_is_checked_and_a_dollar_is_no_name() {
        assert_eq!(
            problems(
                "
contract:
  for_some: {a: {domain: int, ge: 1}, $b: {domain: int}}
  accepts:
    x: [[$add, [$neg, a, a], true], [$neg, a, true], [foo, $x], [], [[$neg, a], true], [$add, a, $neg],
        [$foo, a], [add, a, a], [$add, {b: 1}, 1.5, \"($add a b)\"]]
"
            ),
            [
                "accepts.x[0].$add[0] arity",
                "accepts.x[0].$add[1] reserved_name",
                "accepts.x[1] arity",
                "accepts.x[1].$neg[1] reserved_name",
                "accepts.x[2] syntax",
                "accepts.x[3] syntax",
                "accepts.x[4] syntax",
                "accepts.x[5].$add[1] syntax",
                "accepts.x[6] syntax",
                "accepts.x[7] syntax",
                "accepts.x[8].$add[0] wrong_kind",
                "accepts.x[8].$add[1] syntax",
                "accepts.x[8].$add[2] syntax",
                "for_some.$b syntax",
            ]
        );
    }

    #[test]
    fn operator_words_are_names_and_operators_are_not() {
        assert_eq!(
            problems(
                "
contract:
  for_some: {max: {domain: int}, div: {domain: int}, if: {domain: int}, $add: {domain: int}}
  accepts: {x: [max, [$div, div, 2], [$max, max, div], [max, div, 2], [$add, max, $mul]]}
"
            ),
            [
                "accepts.x[3] syntax",
                "accepts.x[4].$add[1] syntax",
                "for_some.$add syntax",
                "for_some.if reserved_name",
            ]
        );
    }

    #[test]
    fn ne_is_a_number_or_a_list_of_numbers() {
        assert_eq!(
            problems(
                "
contract:
  params:
    j: {domain: int, ne: {a: 1}}
    m: {domain: int, ne: [1, two, [3], \"9007199254740992\"]}
  for_some: {}
  accepts: {x: [1]}
instances: {}
"
            ),
            [
                "params.j.ne not_a_number",
                "params.m.ne[1] not_a_number",
                "params.m.ne[2] not_a_number",
                "params.m.ne[3] bound",
            ]
        );
        let case = read_case(
            "contract: {params: {k: {domain: int, ne: [3, 1/2]}, n: {domain: int, ne: 4}}, \
             for_some: {}, accepts: {x: [1]}}\ninstances: {}",
        )
        .unwrap();
        let ne: Vec<ExcludedDecl> = case
            .contract
            .params
            .unwrap()
            .into_iter()
            .map(|e| e.value.ne.unwrap().value)
            .collect();
        let r = |s: &str| s.parse::<Rat>().unwrap();
        assert_eq!(
            ne,
            [
                ExcludedDecl::List(vec![r("3"), r("1/2")]),
                ExcludedDecl::One(r("4")),
            ]
        );
    }

    #[test]
    fn numbers_past_the_bound() {
        assert_eq!(
            problems(
                "
contract:
  params: {k: {domain: int, ne: \"-9007199254740992\"}}
  for_some: {h: {domain: int, ge: 1, le: \"9007199254740992\", mod: \"18014398509481982/2\"}}
  accepts: {x: [h, [$mul, h, 1/9007199254740992], [$mul, h, 18014398509481982/2]]}
instances: {i: {k: \"1/9007199254740992\"}}
invocations: {v: {instance: i, shapes: {x: [1, \"9007199254740993\", 9007199254740991]}}}
"
            ),
            [
                "$case.invocations.v.shapes.x[1] bound",
                "accepts.x[1].$mul[1] bound",
                "for_some.h.le bound",
                "params.k.ne bound",
            ]
        );
    }

    fn instance_problems(
        case: &Case,
        name: &str,
    ) -> Vec<String> {
        let entry = case
            .instances
            .as_ref()
            .unwrap()
            .iter()
            .find(|e| e.name == name)
            .unwrap();
        match &entry.value.values {
            Ok(_) => vec![],
            Err(ps) => ps.iter().map(|p| format!("{} {}", p.at, p.code)).collect(),
        }
    }

    #[test]
    fn an_instance_keeps_its_own_problems() {
        let case = read_case(
            "
contract: {params: {k: {domain: int}}, for_some: {}, yields: {y: [k]}}
instances:
  ok: {k: 2}
  word: {k: two}
  huge: {k: \"9007199254740992\"}
  list: [1]
  inner: {k: [1], 1x: 2}
",
        )
        .unwrap();
        assert!(instance_problems(&case, "ok").is_empty());
        assert_eq!(
            instance_problems(&case, "word"),
            ["$case.instances.word.k not_a_number"]
        );
        assert_eq!(
            instance_problems(&case, "huge"),
            ["$case.instances.huge.k bound"]
        );
        assert_eq!(
            instance_problems(&case, "list"),
            ["$case.instances.list wrong_kind"]
        );
        assert_eq!(
            instance_problems(&case, "inner"),
            [
                "$case.instances.inner.1x syntax",
                "$case.instances.inner.k not_a_number"
            ]
        );
        // An entry whose key is not a name is no instance: its problems are
        // the case's.
        assert_eq!(
            problems(
                "contract: {params: {}, for_some: {}, yields: {y: [1]}}\ninstances: {1x: {k: two}}"
            ),
            [
                "$case.instances.1x syntax",
                "$case.instances.1x.k not_a_number"
            ]
        );
    }

    #[test]
    fn a_valid_case_reads_whole() {
        let case = read_case(
            "
contract:
  params: {tile: {domain: int_ge_1}}
  for_some: {b: {domain: int, ge: 1, witness: internal}}
  let:
    half: {be: [$ratio, b, 2], domain: int}
    t2: [$mul, tile, 2]
  rules: {r: [$eq, b, 2]}
  requires: {q: {term: b, when: [[$eq, b, 2]], domain: int}}
  accepts: {x: [b, 3/2]}
  yields: {y: [half]}
instances: {i: {tile: 0x10}}
invocations: {v: {instance: i, shapes: {x: [1, \"3/2\"]}}}
",
        )
        .unwrap();
        let c = &case.contract;
        assert_eq!(c.lets[0].value.be.at.to_string(), "let.half.be");
        assert_eq!(c.lets[1].value.be.at.to_string(), "let.t2");
        assert_eq!(
            c.requires[0].value.when[0].at.to_string(),
            "requires.q.when[0]"
        );
        assert_eq!(
            c.accepts[0].value[1].value,
            Expr::Num("3/2".parse().unwrap())
        );
        assert_eq!(c.lets[1].value.be.value.to_string(), "[$mul, tile, 2]");
        let inst = &case.instances.as_ref().unwrap()[0].value;
        assert_eq!(inst.values.as_ref().unwrap()[0].value, Rat::from(16));
        assert_eq!(
            case.invocations[0].value.shapes[0].value[1],
            "3/2".parse().unwrap()
        );
    }

    #[test]
    fn name_label_and_description_are_kept_in_the_tree() {
        let case = read_case(
            "
contract:
  name: pad
  label: \"Padding: n ≥ 1\"
  description: |
    The yielded dim.

    One past the accepted one.
  for_some: {pad: {domain: int}}
  accepts: {t: [pad]}
",
        )
        .unwrap();
        let c = &case.contract;
        let name = c.name.as_ref().unwrap();
        assert_eq!(
            (name.at.to_string(), name.value.as_str()),
            ("name".to_string(), "pad")
        );
        let label = c.label.as_ref().unwrap();
        assert_eq!(label.at.to_string(), "label");
        assert_eq!(label.value.as_str(), "Padding: n ≥ 1");
        let description = c.description.as_ref().unwrap();
        assert_eq!(description.at.to_string(), "description");
        assert_eq!(
            description.value.as_str(),
            "The yielded dim.\n\nOne past the accepted one.\n"
        );

        let bare = read_case("contract: {for_some: {}, yields: {y: [1]}}").unwrap();
        assert_eq!(
            (
                bare.contract.name,
                bare.contract.label,
                bare.contract.description
            ),
            (None, None, None)
        );
    }

    #[test]
    fn a_name_is_a_name_position() {
        let at = |name: &str| {
            problems(&format!(
                "contract: {{name: {name}, for_some: {{}}, yields: {{y: [1]}}}}"
            ))
        };
        assert_eq!(at("Pad"), ["name syntax"]);
        assert_eq!(at("1x"), ["name syntax"]);
        assert_eq!(at("$add"), ["name syntax"]);
        assert_eq!(at("[pad]"), ["name syntax"]);
        assert_eq!(at("{a: 1}"), ["name syntax"]);
        assert_eq!(at("3"), ["name syntax"]);
        assert_eq!(at("off"), ["name reserved_name"]);
        assert_eq!(at("class"), ["name reserved_name"]);
        assert_eq!(at("true"), ["name reserved_name"]);
        assert_eq!(at("~"), ["name reserved_name"]);
        assert!(at("pad_2").is_empty());
    }

    #[test]
    fn a_label_and_a_description_are_text_positions() {
        for key in ["label", "description"] {
            let at = |value: &str| {
                problems(&format!(
                    "contract: {{{key}: {value}, for_some: {{}}, yields: {{y: [1]}}}}"
                ))
            };
            let wrong = [format!("{key} wrong_kind")];
            for value in ["3", "1.5", "true", "~", "[a]", "{a: 1}", "0x10"] {
                assert_eq!(at(value), wrong, "{key}: {value}");
            }
            for value in ["\"3\"", "'true'", "\"\"", "a b", "\"é ≥ 語 🦀\""] {
                assert!(at(value).is_empty(), "{key}: {value}");
            }
            let form = [format!("{key} text_form")];
            for value in [
                "\"a\\tb\"",
                "\"a\\rb\"",
                "\"a\\x00\"",
                "\"\\x7f\"",
                "\"\\N\"",
            ] {
                assert_eq!(at(value), form, "{key}: {value}");
            }
        }
        let line = |key: &str| {
            problems(&format!(
                "contract: {{{key}: \"two\\nlines\", for_some: {{}}, yields: {{y: [1]}}}}"
            ))
        };
        assert_eq!(line("label"), ["label text_form"]);
        assert!(line("description").is_empty());
    }

    #[test]
    fn a_label_has_at_most_80_characters() {
        let at = |label: String| {
            problems(&format!(
                "contract: {{label: \"{label}\", for_some: {{}}, yields: {{y: [1]}}}}"
            ))
        };
        assert!(at("語".repeat(80)).is_empty());
        assert_eq!(at("語".repeat(81)), ["label text_form"]);
    }

    #[test]
    fn a_contract_with_text_problems_is_checked_whole() {
        assert_eq!(
            problems(
                "contract: {name: Pad, label: [x], description: \"\\t\", for_some: {h: 1}, \
                 accepts: {t: [h]}}"
            ),
            [
                "description text_form",
                "for_some.h wrong_kind",
                "label wrong_kind",
                "name syntax",
            ]
        );
    }

    proptest::proptest! {
        /// Read keeps a contract's name, label and description as written,
        /// and the rest of the case as it is without them.
        #[test]
        fn name_label_and_description_read_back_as_written(
            text in crate::testing::case(),
            described in crate::testing::described(),
        ) {
            let with = read_case(&described.in_case(&text));
            let without = read_case(&text);
            match (with, without) {
                (Ok(with), Ok(without)) => {
                    let c = &with.contract;
                    proptest::prop_assert_eq!(
                        c.name.as_ref().map(|n| n.value.as_str()),
                        described.name.as_deref()
                    );
                    proptest::prop_assert_eq!(
                        c.label.as_ref().map(|l| l.value.as_str()),
                        described.label.as_deref()
                    );
                    proptest::prop_assert_eq!(
                        c.description.as_ref().map(|d| d.value.as_str()),
                        described.description.as_deref()
                    );
                    let mut bare = with.clone();
                    bare.contract.name = None;
                    bare.contract.label = None;
                    bare.contract.description = None;
                    proptest::prop_assert_eq!(bare, without);
                }
                (Err(with), Err(without)) => proptest::prop_assert_eq!(with, without),
                (with, without) => proptest::prop_assert!(
                    false,
                    "with: {:?}\nwithout: {:?}",
                    with.err(),
                    without.err()
                ),
            }
        }

        /// A label or a description that breaks the text rules is
        /// `text_form`, at its key, and nothing else.
        #[test]
        fn text_that_breaks_the_rules_is_text_form(
            label in crate::testing::bad_label(),
            description in crate::testing::bad_description(),
            in_label in proptest::bool::ANY,
        ) {
            let (key, described) = if in_label {
                ("label", crate::testing::Described { name: None, label: Some(label), description: None })
            } else {
                ("description", crate::testing::Described { name: None, label: None, description: Some(description) })
            };
            let text = described.in_case("contract:\n  for_some: {}\n  yields: {y: [1]}\n");
            proptest::prop_assert_eq!(problems(&text), [format!("{key} text_form")], "{}", text);
        }
    }
}
