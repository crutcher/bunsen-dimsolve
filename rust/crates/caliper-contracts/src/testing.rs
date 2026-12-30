//! Shared test helpers: random contracts over L0's operators, as case text,
//! and the conformance corpus's cases ([`corpus_cases`]).
//!
//! [`case`] generates a case whose contract has up to four variables, an
//! optional parameter `k`, one accepted shape `x` of one to four dims, up to
//! two equality rules, one yielded dim, and two invocations. Its dims are
//! variables alone or expressions of `$add`, `$sub`, `$neg`, `$mul` and
//! `$ratio` over the variables, small constants and `k`, so some are solved at
//! L0, some need inversion, some are undetermined or need a block, and some are
//! invalid.
//!
//! [`triangular`] generates a case that L1 always solves: each variable is
//! read once by its own equation, inside steps that L1 inverts.
//!
//! [`blocks`] generates a case of affine equations, solved together at L2:
//! sums of the variables, each scaled by a constant, the parameter, or a
//! variable read directly, so that some blocks' coefficients are constant,
//! some are known at instantiate, and some at the call. [`wide_blocks`] gives
//! such cases with given values near the bound now and then.
//!
//! [`quasi`] generates a case over L3's divisions: `$div`, `$mod`, `$floor` and
//! `$ceil` of affine dividends, by constant or parameter divisors, written in
//! pairs that share a division, alone, or beside the dividend's variable, so
//! that some divisions are bound with their dividends, some by inversion, some
//! by their defining equations, some in blocks, and some leave strides.
//! [`wide_quasi`] gives such cases with given values near the bound now and
//! then.
//!
//! [`piecewise`] generates a case over L4's piecewise terms: each variable
//! read alone, or under an `$abs`, a `$max`, a `$min` or an `$if`, with a
//! condition over the variable or over a parameter, so that some contracts
//! split into several cases, some cases are dropped at instantiate, some
//! calls have one case that holds, several, or none, and some contracts are
//! left a case's family of values, beyond L4.
//!
//! [`powers`] generates a case over L5's powers: each variable read alone, or
//! in the base or the exponent of a `$pow`, by a constant or the parameter
//! `k`, with memberships that give the base's sign or not, so that some
//! contracts are solved by roots and logs, some are beyond L5, some
//! instances leave a variable free, and some calls have no root or log.
//!
//! [`undecided`] generates a case whose split variable `c` sits in the way
//! another variable `h` is inverted: in a factor of a `$mul`, the numerator
//! over `h`, with a quotient that may be 0, a power's exponent or base, or a
//! `$ratio`'s own divisor; so that
//! a case's way fails undecided at one level or another, beside a case that
//! holds, and some inputs have two solutions.
//!
//! [`described`] generates a contract's `name`, `label` and `description`,
//! which [`Described::in_case`] puts into a generated case: labels to 80
//! characters, and descriptions over several lines, past ASCII, written as
//! literal block scalars or double-quoted ones. [`bad_label`] and
//! [`bad_description`] give strings that break the text rules.

use proptest::prelude::*;

use crate::{
    case::Case,
    problem::Problems,
    rational::Rat,
    read::{
        read_case_node,
        unreadable,
    },
    yaml::{
        self,
        Node,
        Scalar,
    },
};

/// The conformance corpus's cases, each by its id, its path from the corpus's
/// folder, as read from the case document its folder gives (`spec/format.md`,
/// A case's folder): `contract.yaml` as `contract`, `instances.yaml` as
/// `instances`, and each test's `instance` and `given` as an invocation. A
/// folder with a `contract.yaml` is a case, and any other a group, searched
/// for cases at any depth. The order of the invocations and the corpus's form
/// don't matter here; the conformance runner checks both.
pub fn corpus_cases() -> Vec<(String, Result<Case, Problems>)> {
    fn dirs(dir: &std::path::Path) -> Vec<std::path::PathBuf> {
        let mut out: Vec<_> = std::fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().path())
            .filter(|p| p.is_dir())
            .collect();
        out.sort();
        out
    }
    fn file(path: &std::path::Path) -> Option<Result<Node, ()>> {
        let text = std::fs::read_to_string(path).ok()?;
        Some(yaml::read(&text).map_err(|_| ()))
    }
    fn entry(
        key: &str,
        value: Node,
    ) -> (Scalar, Node) {
        (Scalar::string(key), value)
    }
    /// The case folders under a group's folder, each with its id.
    fn case_dirs(
        dir: &std::path::Path,
        prefix: &str,
        out: &mut Vec<(String, std::path::PathBuf)>,
    ) {
        for sub in dirs(dir) {
            let id = format!("{prefix}{}", sub.file_name().unwrap().to_string_lossy());
            if sub.join("contract.yaml").exists() {
                out.push((id, sub));
            } else {
                case_dirs(&sub, &format!("{id}/"), out);
            }
        }
    }
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../conformance");
    let mut cases = Vec::new();
    case_dirs(&root, "", &mut cases);
    let mut out = Vec::new();
    for (id, case) in cases {
        let assembled = (|| {
            let mut doc = vec![entry(
                "contract",
                file(&case.join("contract.yaml")).unwrap()?,
            )];
            if let Some(instances) = file(&case.join("instances.yaml")) {
                doc.push(entry("instances", instances?));
            }
            let mut invocations = Vec::new();
            let tests = case.join("tests");
            let mut names: Vec<_> = std::fs::read_dir(&tests)
                .map(|d| d.map(|e| e.unwrap().path()).collect())
                .unwrap_or_default();
            names.retain(|p: &std::path::PathBuf| {
                p.extension().is_some_and(|e| e == "yaml")
                    && p.file_name().is_some_and(|n| n != "index.yaml")
            });
            names.sort();
            for path in names {
                let Node::Map(keys) = file(&path).unwrap()? else {
                    return Err(());
                };
                let name = path.file_stem().unwrap().to_string_lossy().to_string();
                let invocation = keys
                    .into_iter()
                    .filter_map(|(k, v)| match k.text.as_str() {
                        "instance" => Some(entry("instance", v)),
                        "given" => Some(entry("shapes", v)),
                        _ => None,
                    })
                    .collect();
                invocations.push(entry(&name, Node::Map(invocation)));
            }
            if !invocations.is_empty() {
                doc.push(entry("invocations", Node::Map(invocations)));
            }
            Ok(Node::Map(doc))
        })();
        let read = match assembled {
            Ok(node) => read_case_node(&node),
            Err(()) => Err(unreadable()),
        };
        out.push((id, read));
    }
    out
}

/// The variables a generated contract may read.
const VARS: [&str; 4] = ["a", "b", "c", "d"];

/// An expression over the variables, small constants and, when there is one,
/// the parameter `k`.
fn expr(with_param: bool) -> impl Strategy<Value = String> {
    let leaf = prop_oneof![
        4 => prop::sample::select(VARS.to_vec()).prop_map(String::from),
        2 => (-2i64..5).prop_map(|n| n.to_string()),
        1 => Just(if with_param { "k" } else { "3" }.to_string()),
    ];
    leaf.prop_recursive(2, 8, 2, |inner| {
        prop_oneof![
            (inner.clone(), inner.clone()).prop_map(|(a, b)| format!("[$add, {a}, {b}]")),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| format!("[$sub, {a}, {b}]")),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| format!("[$mul, {a}, {b}]")),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| format!("[$ratio, {a}, {b}]")),
            inner.prop_map(|a| format!("[$neg, {a}]")),
        ]
    })
}

/// A dim: a variable alone, half the time.
fn dim(with_param: bool) -> impl Strategy<Value = String> {
    prop_oneof![
        prop::sample::select(VARS.to_vec()).prop_map(String::from),
        expr(with_param),
    ]
}

/// An equality rule: a variable alone on its left, half the time.
fn rule(with_param: bool) -> impl Strategy<Value = String> {
    prop_oneof![
        (prop::sample::select(VARS.to_vec()), expr(with_param))
            .prop_map(|(v, e)| format!("[$eq, {v}, {e}]")),
        (expr(with_param), expr(with_param)).prop_map(|(a, b)| format!("[$eq, {a}, {b}]")),
    ]
}

/// Whether an expression's text names a name.
fn names(
    text: &str,
    name: &str,
) -> bool {
    text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .any(|t| t == name)
}

/// A generated case's text.
pub(crate) fn case() -> impl Strategy<Value = String> {
    any::<bool>()
        .prop_flat_map(|with_param| {
            (
                Just(with_param),
                prop::collection::vec(
                    prop::sample::select(vec![
                        "{domain: int}",
                        "{domain: rat}",
                        "{domain: int, ge: 1}",
                    ]),
                    VARS.len(),
                ),
                prop::collection::vec(dim(with_param), 1..=4),
                prop::collection::vec(rule(with_param), 0..=2),
                expr(with_param),
                -1i64..3,
            )
        })
        .prop_flat_map(|(with_param, memberships, dims, rules, y, k)| {
            let n = dims.len();
            (
                Just((with_param, memberships, dims, rules, y, k)),
                prop::collection::vec(prop::collection::vec(-1i64..10, n), 2),
            )
        })
        .prop_map(|((with_param, memberships, dims, rules, y, k), givens)| {
            let body = format!("{dims:?} {rules:?} {y}");
            let for_some: Vec<String> = VARS
                .iter()
                .zip(&memberships)
                .filter(|(v, _)| names(&body, v))
                .map(|(v, m)| format!("{v}: {m}"))
                .collect();
            let rules: Vec<String> = rules
                .iter()
                .enumerate()
                .map(|(i, r)| format!("r{i}: {r}"))
                .collect();
            let mut text = String::from("contract:\n");
            if with_param {
                text.push_str("  params: {k: {domain: int}}\n");
            }
            text.push_str(&format!("  for_some: {{{}}}\n", for_some.join(", ")));
            if !rules.is_empty() {
                text.push_str(&format!("  rules: {{{}}}\n", rules.join(", ")));
            }
            text.push_str(&format!("  accepts: {{x: [{}]}}\n", dims.join(", ")));
            text.push_str(&format!("  yields: {{y: [{y}]}}\n"));
            let instance = if with_param {
                text.push_str(&format!("instances: {{i: {{k: {k}}}}}\n"));
                "instance: i, "
            } else {
                ""
            };
            text.push_str("invocations:\n");
            for (j, g) in givens.iter().enumerate() {
                let g: Vec<String> = g.iter().map(i64::to_string).collect();
                text.push_str(&format!(
                    "  g{j}: {{{instance}shapes: {{x: [{}]}}}}\n",
                    g.join(", ")
                ));
            }
            text
        })
}

/// A factor that may be inverted past: a nonzero constant, an earlier
/// variable, or the parameter `k`.
fn factor(earlier: Vec<&'static str>) -> impl Strategy<Value = String> {
    let mut leaves: Vec<String> = earlier.iter().map(|v| v.to_string()).collect();
    leaves.extend(["2", "-3", "1/2", "k"].map(String::from));
    prop::sample::select(leaves)
}

/// An expression that reads `v` once, inside up to three steps of `$add`,
/// `$sub`, `$neg`, `$mul` and `$ratio`, with every other operand a factor of
/// earlier variables, constants and `k`.
fn wrapped(
    v: &'static str,
    earlier: Vec<&'static str>,
) -> impl Strategy<Value = String> {
    prop::collection::vec((0usize..7, factor(earlier)), 0..=3).prop_map(move |steps| {
        steps
            .into_iter()
            .fold(v.to_string(), |x, (op, f)| match op {
                0 => format!("[$add, {x}, {f}]"),
                1 => format!("[$sub, {f}, {x}]"),
                2 => format!("[$sub, {x}, {f}]"),
                3 => format!("[$mul, {f}, {x}]"),
                4 => format!("[$ratio, {x}, {f}]"),
                5 => format!("[$ratio, {f}, {x}]"),
                _ => format!("[$neg, {x}]"),
            })
    })
}

/// A triangular case: each of the variables `a` to `d`, rational, is read
/// once by its own equation, an accepted dim or a rule whose other side is
/// an earlier variable, inside steps that L1 inverts, with earlier variables
/// as the other operands. L1 solves every one, and L0 some. The parameter
/// `k` has the value given.
pub(crate) fn triangular() -> impl Strategy<Value = String> {
    let eq = |i: usize| {
        let v = VARS[i];
        let earlier: Vec<&'static str> = VARS[..i].to_vec();
        (
            wrapped(v, earlier.clone()),
            prop::bool::weighted(0.25),
            prop::sample::select(VARS[..i.max(1)].to_vec()),
        )
            .prop_map(move |(e, as_rule, x)| (e, as_rule && i > 0, x))
    };
    (eq(0), eq(1), eq(2), eq(3), prop_oneof![3 => Just(2i64), 1 => Just(-1i64), 1 => Just(0i64)]).prop_map(
        |(e0, e1, e2, e3, k)| {
            let mut dims = Vec::new();
            let mut rules = Vec::new();
            for (i, (e, as_rule, x)) in [e0, e1, e2, e3].into_iter().enumerate() {
                if as_rule {
                    rules.push(format!("r{i}: [$eq, {x}, {e}]"));
                } else {
                    dims.push(e);
                }
            }
            let mut text = String::from(
                "contract:\n  params: {k: {domain: int}}\n  for_some: {a: {domain: rat}, b: {domain: rat}, c: {domain: rat}, d: {domain: rat}}\n",
            );
            if !rules.is_empty() {
                text.push_str(&format!("  rules: {{{}}}\n", rules.join(", ")));
            }
            text.push_str(&format!("  accepts: {{x: [{}]}}\n", dims.join(", ")));
            text.push_str(&format!("  yields: {{y: [[$add, a, b, c, d]]}}\ninstances: {{i: {{k: {k}}}}}\n"));
            text
        },
    )
}

/// A coefficient of an affine term: a constant, the parameter `k`, a sum
/// over it, or `d`, which a case may read directly.
fn coefficient() -> impl Strategy<Value = String> {
    prop::sample::select(vec!["2", "-1", "3", "1/2", "k", "[$add, k, 1]", "d"])
        .prop_map(String::from)
}

/// An affine term over a variable: alone, scaled, divided or negated.
fn affine_term() -> impl Strategy<Value = String> {
    (
        prop::sample::select(VARS[..3].to_vec()),
        0usize..5,
        coefficient(),
    )
        .prop_map(|(v, form, c)| match form {
            0 => v.to_string(),
            1 => format!("[$mul, {c}, {v}]"),
            2 => format!("[$mul, {v}, {c}]"),
            3 => format!("[$ratio, {v}, {c}]"),
            _ => format!("[$neg, {v}]"),
        })
}

/// An affine expression: a sum of one to three terms, and, most of the time,
/// a constant that keeps a dim positive.
fn affine_expr() -> impl Strategy<Value = String> {
    (
        prop::collection::vec(affine_term(), 1..=3),
        prop_oneof![1 => Just(0i64), 3 => 10i64..20],
    )
        .prop_map(|(terms, c)| {
            let mut terms = terms;
            if c != 0 {
                terms.push(c.to_string());
            }
            if terms.len() == 1 {
                terms.remove(0)
            } else {
                format!("[$add, {}]", terms.join(", "))
            }
        })
}

/// A case of affine equations in `a`, `b` and `c`, with `d` read directly
/// half the time: two to four accepted dims, and up to one equality rule,
/// with the parameter `k` of the value given, and two invocations.
pub(crate) fn blocks() -> impl Strategy<Value = String> {
    blocks_with((-2i64..30).boxed())
}

/// A case as [`blocks`] gives, but with given values that are, now and then,
/// near the bound, so that a block's values and its terms may be past it.
pub(crate) fn wide_blocks() -> impl Strategy<Value = String> {
    let b = crate::rational::BOUND;
    blocks_with(
        prop_oneof![6 => -2i64..30, 1 => (b - 40)..=b, 1 => (b / 2 - 20)..(b / 2 + 20)].boxed(),
    )
}

/// A case as [`blocks`] gives, with each given value drawn from `given`.
fn blocks_with(given: BoxedStrategy<i64>) -> impl Strategy<Value = String> {
    (
        prop::collection::vec(
            prop::sample::select(vec!["{domain: int}", "{domain: rat}"]),
            VARS.len(),
        ),
        any::<bool>(),
        prop::collection::vec(affine_expr(), 2..=4),
        prop::option::weighted(0.3, (affine_expr(), affine_expr())),
        prop_oneof![3 => Just(2i64), 1 => Just(-1i64), 1 => Just(0i64), 1 => Just(1i64)],
    )
        .prop_flat_map(move |(memberships, direct, mut dims, rule, k)| {
            if direct {
                dims.insert(0, "d".to_string());
            }
            let n = dims.len();
            (
                Just((memberships, dims, rule, k)),
                prop::collection::vec(prop::collection::vec(given.clone(), n), 2),
            )
        })
        .prop_map(|((memberships, dims, rule, k), givens)| {
            let for_some: Vec<String> = VARS
                .iter()
                .zip(&memberships)
                .map(|(v, m)| format!("{v}: {m}"))
                .collect();
            let mut text = String::from("contract:\n  params: {k: {domain: int}}\n");
            text.push_str(&format!("  for_some: {{{}}}\n", for_some.join(", ")));
            if let Some((l, r)) = rule {
                text.push_str(&format!("  rules: {{r0: [$eq, {l}, {r}]}}\n"));
            }
            text.push_str(&format!("  accepts: {{x: [{}]}}\n", dims.join(", ")));
            text.push_str(
                "  yields: {y: [[$add, [$mul, a, a], [$mul, b, b], [$mul, c, c], [$mul, d, d], 1]]}\n",
            );
            text.push_str(&format!("instances: {{i: {{k: {k}}}}}\ninvocations:\n"));
            for (j, g) in givens.iter().enumerate() {
                let g: Vec<String> = g.iter().map(i64::to_string).collect();
                text.push_str(&format!(
                    "  g{j}: {{instance: i, shapes: {{x: [{}]}}}}\n",
                    g.join(", ")
                ));
            }
            text
        })
}

/// A dividend over the variable `v`: `v` itself most of the time, or an
/// affine expression of it, now and then with another variable.
fn dividend(v: &'static str) -> impl Strategy<Value = String> {
    (0usize..8, prop::sample::select(VARS[..3].to_vec())).prop_map(move |(form, w)| match form {
        0..=2 => v.to_string(),
        3 => format!("[$add, {v}, 1]"),
        4 => format!("[$mul, 2, {v}]"),
        5 => format!("[$ratio, {v}, 2]"),
        6 => format!("[$sub, {v}, {w}]"),
        _ => format!("[$add, {v}, {w}]"),
    })
}

/// A divisor: a positive constant, the parameter `k`, or a sum over it.
fn divisor() -> impl Strategy<Value = String> {
    prop::sample::select(vec!["2", "3", "4", "1/2", "k", "[$add, k, 1]"]).prop_map(String::from)
}

/// The dims that one pattern writes over the variable `v`: `v` alone, a
/// division's terms (a pair sharing it, or one alone), a division beside
/// `v`, or an affine expression.
fn division_dims(v: &'static str) -> impl Strategy<Value = Vec<String>> {
    (
        0usize..10,
        dividend(v),
        divisor(),
        affine_expr(),
        prop::sample::select(VARS[..3].to_vec()),
    )
        .prop_map(move |(form, e, c, affine, w)| match form {
            0 => vec![v.to_string()],
            1 => vec![format!("[$div, {e}, {c}]"), format!("[$mod, {e}, {c}]")],
            2 => vec![format!("[$mod, {e}, {c}]"), format!("[$div, {e}, {c}]")],
            3 => vec![
                format!("[$floor, [$ratio, {e}, {c}]]"),
                format!("[$mod, [$ratio, {e}, {c}], 1]"),
            ],
            4 => vec![
                format!("[$ceil, [$ratio, {e}, {c}]]"),
                format!("[$mod, [$neg, [$ratio, {e}, {c}]], 1]"),
            ],
            5 => vec![format!("[$div, {e}, {c}]")],
            6 => vec![
                format!("[$add, [$div, {v}, 4], [$mul, 2, {v}]]"),
                format!("[$mod, {v}, 4]"),
            ],
            7 => vec![format!("[$add, {v}, [$div, {w}, {c}]]")],
            8 => vec![affine],
            _ => vec![
                format!("[$add, [$div, {e}, {c}], [$mod, {e}, {c}]]"),
                format!("[$div, {e}, {c}]"),
            ],
        })
}

/// A case of divisions over `a`, `b` and `c`, with given values that are small.
pub(crate) fn quasi() -> impl Strategy<Value = String> {
    quasi_with((-1i64..30).boxed())
}

/// A case as [`quasi`] gives, but with given values that are, now and then,
/// near the bound, so that a quotient, or a dividend from its defining
/// equation, may be past it.
pub(crate) fn wide_quasi() -> impl Strategy<Value = String> {
    let b = crate::rational::BOUND;
    quasi_with(
        prop_oneof![8 => -1i64..30, 1 => (b - 40)..=b, 1 => (b / 3 - 20)..(b / 3 + 20)].boxed(),
    )
}

/// A case as [`quasi`] gives, with each given value drawn from `given`: one
/// pattern of dims for each variable, shuffled, up to one rule over a
/// division, a yield over divisions, and two invocations.
fn quasi_with(given: BoxedStrategy<i64>) -> impl Strategy<Value = String> {
    (
        prop::collection::vec(
            prop::sample::select(vec![
                "{domain: int}",
                "{domain: int, ge: 0}",
                "{domain: rat}",
            ]),
            3,
        ),
        (division_dims("a"), division_dims("b"), division_dims("c")),
        any::<u64>(),
        prop::option::weighted(
            0.3,
            (
                prop::sample::select(VARS[..3].to_vec()),
                dividend("a"),
                divisor(),
                any::<bool>(),
            ),
        ),
        prop_oneof![3 => Just(3i64), 2 => Just(2i64), 1 => Just(1i64), 1 => Just(0i64), 1 => Just(-1i64)],
    )
        .prop_flat_map(move |(memberships, (da, db, dc), seed, rule, k)| {
            let mut dims: Vec<String> = da.into_iter().chain(db).chain(dc).collect();
            // A deterministic shuffle from the seed.
            let mut state = seed | 1;
            for i in (1..dims.len()).rev() {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                dims.swap(i, (state % (i as u64 + 1)) as usize);
            }
            let n = dims.len();
            (
                Just((memberships, dims, rule, k)),
                prop::collection::vec(prop::collection::vec(given.clone(), n), 2),
            )
        })
        .prop_map(|((memberships, dims, rule, k), givens)| {
            let for_some: Vec<String> = VARS[..3]
                .iter()
                .zip(&memberships)
                .map(|(v, m)| format!("{v}: {m}"))
                .collect();
            let mut text = String::from("contract:\n  params: {k: {domain: int}}\n");
            text.push_str(&format!("  for_some: {{{}}}\n", for_some.join(", ")));
            if let Some((v, e, c, quotient)) = rule {
                let op = if quotient { "$div" } else { "$mod" };
                text.push_str(&format!("  rules: {{r0: [$eq, [{op}, {e}, {c}], {v}]}}\n"));
            }
            text.push_str(&format!("  accepts: {{x: [{}]}}\n", dims.join(", ")));
            text.push_str("  yields: {y: [[$add, [$mod, a, 2], [$div, b, 3], [$ceil, [$ratio, c, 2]], 10]]}\n");
            text.push_str(&format!("instances: {{i: {{k: {k}}}}}\ninvocations:\n"));
            for (j, g) in givens.iter().enumerate() {
                let g: Vec<String> = g.iter().map(i64::to_string).collect();
                text.push_str(&format!(
                    "  g{j}: {{instance: i, shapes: {{x: [{}]}}}}\n",
                    g.join(", ")
                ));
            }
            text
        })
}

/// The dim that reads a variable, in one of the piecewise patterns: alone, or
/// one-to-one in each piece, under the parameter `k`, or with a piece that
/// drops it.
fn piecewise_dim(v: &'static str) -> impl Strategy<Value = String> {
    (0usize..10, 0i64..6).prop_map(move |(pattern, c)| match pattern {
        0 | 8 | 9 => v.to_string(),
        1 => format!("[$abs, [$sub, {v}, {c}]]"),
        2 => format!("[$max, [$mul, 2, {v}], [$add, {v}, {c}]]"),
        3 => format!("[$min, [$mul, 3, {v}], [$add, {v}, {c}]]"),
        4 => format!("[$if, [$gt, k, 0], [$add, {v}, k], [$mul, k, {v}]]"),
        5 => format!("[$if, [$lt, {v}, {c}], [$add, {v}, 1], [$mul, 2, {v}]]"),
        6 => format!("[$add, [$abs, {v}], {c}]"),
        _ => format!("[$max, {v}, {c}]"),
    })
}

/// A case over L4's piecewise terms: each of three variables read by one
/// dim, in a piecewise pattern, in shuffled order; now and then a check of a
/// `$max` over two of them, or a comparison rule; a yield over pieces; and
/// two invocations.
pub(crate) fn piecewise() -> impl Strategy<Value = String> {
    (
        prop::collection::vec(
            prop::sample::select(vec![
                "{domain: int}",
                "{domain: int, ge: 1}",
                "{domain: int, ge: 0, le: 6}",
                "{domain: rat}",
            ]),
            3,
        ),
        (piecewise_dim("a"), piecewise_dim("b"), piecewise_dim("c")),
        any::<u64>(),
        prop::option::weighted(0.3, Just("[$max, a, b]")),
        prop::option::weighted(0.3, Just("[$lt, a, [$add, b, 5]]")),
        prop_oneof![2 => Just(2i64), 1 => Just(1i64), 1 => Just(0i64), 1 => Just(-1i64)],
        prop::collection::vec(prop::collection::vec(-2i64..14, 4), 2),
    )
        .prop_map(
            |(memberships, (da, db, dc), seed, check, rule, k, givens)| {
                let mut dims = vec![da, db, dc];
                // A deterministic shuffle from the seed.
                let mut state = seed | 1;
                for i in (1..dims.len()).rev() {
                    state ^= state << 13;
                    state ^= state >> 7;
                    state ^= state << 17;
                    dims.swap(i, (state % (i as u64 + 1)) as usize);
                }
                dims.extend(check.map(String::from));
                let for_some: Vec<String> = VARS[..3]
                    .iter()
                    .zip(&memberships)
                    .map(|(v, m)| format!("{v}: {m}"))
                    .collect();
                let mut text = String::from("contract:\n  params: {k: {domain: int}}\n");
                text.push_str(&format!("  for_some: {{{}}}\n", for_some.join(", ")));
                if let Some(r) = rule {
                    text.push_str(&format!("  rules: {{r0: {r}}}\n"));
                }
                text.push_str(&format!("  accepts: {{x: [{}]}}\n", dims.join(", ")));
                text.push_str("  yields: {y: [[$add, [$max, a, b], [$abs, [$sub, c, 2]], 1]]}\n");
                text.push_str(&format!("instances: {{i: {{k: {k}}}}}\ninvocations:\n"));
                for (j, g) in givens.iter().enumerate() {
                    let g: Vec<String> = g[..dims.len()].iter().map(i64::to_string).collect();
                    text.push_str(&format!(
                        "  g{j}: {{instance: i, shapes: {{x: [{}]}}}}\n",
                        g.join(", ")
                    ));
                }
                text
            },
        )
}

/// The number of power patterns [`power_dim`] writes.
const POWER_PATTERNS: usize = 12;

/// The dim that reads a variable, in one of the power patterns: alone, in a
/// root's base, by a constant or the parameter `k`, or through a sym whose
/// declared membership gives its sign; or in a log's exponent; or in both a
/// base and an exponent.
fn power_dim(
    v: &str,
    pattern: usize,
) -> String {
    match pattern {
        0 => v.to_string(),
        1 => format!("[$pow, {v}, 2]"),
        2 => format!("[$pow, {v}, 3]"),
        3 => format!("[$pow, {v}, -2]"),
        4 => format!("[$pow, {v}, k]"),
        5 => format!("[$pow, 2, {v}]"),
        6 => format!("[$pow, 1/3, {v}]"),
        7 => format!("[$pow, k, {v}]"),
        8 => format!("[$add, [$mul, 2, [$pow, {v}, 2]], 1]"),
        9 => format!("[$pow, [$add, {v}, 1], 3]"),
        10 => format!("[$pow, s_{v}, 2]"),
        _ => format!("[$add, [$pow, 3, [$sub, {v}, 1]], {v}]"),
    }
}

/// The value a power pattern's dim takes forward, with the variable `w` and
/// the parameter `k`; `None` where it has none.
fn power_dim_value(
    pattern: usize,
    w: &Rat,
    k: i64,
) -> Option<Rat> {
    let r = |n: i64| Rat::from(n);
    let pow = |b: &Rat, e: &Rat| b.bounded_pow(e).and_then(Result::ok);
    match pattern {
        0 => Some(w.clone()),
        1 => pow(w, &r(2)),
        2 => pow(w, &r(3)),
        3 => pow(w, &r(-2)),
        4 => pow(w, &r(k)),
        5 => pow(&r(2), w),
        6 => pow(&r(1).checked_div(&r(3))?, w),
        7 => pow(&r(k), w),
        8 => Some(r(2) * pow(w, &r(2))? + r(1)),
        9 => pow(&(w.clone() + r(1)), &r(3)),
        10 => pow(&(w.clone() - r(1)), &r(2)),
        _ => Some(pow(&r(3), &(w.clone() - r(1)))? + w.clone()),
    }
}

/// A case over L5's powers: each of three variables read by one dim, in a
/// power pattern; a yield over powers; the parameter `k`, which may fail an
/// inversion's requirement; and two invocations: the first of the given values
/// that a chosen witness gives forward, the second of values that are often
/// powers.
pub(crate) fn powers() -> impl Strategy<Value = String> {
    (
        prop::collection::vec(
            prop::sample::select(vec![
                "{domain: int}",
                "{domain: int, ge: 1}",
                "{domain: int, ge: 0}",
                "{domain: int, le: -1}",
                "{domain: rat, gt: 0}",
            ]),
            3,
        ),
        prop::collection::vec(0..POWER_PATTERNS, 3),
        prop_oneof![3 => Just(2i64), 2 => Just(3i64), 1 => Just(-1i64), 1 => Just(0i64), 1 => Just(1i64)],
        prop::collection::vec(0usize..4, 3),
        prop::collection::vec(
            prop::sample::select(vec![
                "1", "2", "3", "4", "8", "9", "16", "27", "6", "7", "0", "-8", "1/4", "1/9", "5",
            ]),
            3,
        ),
    )
        .prop_map(|(memberships, patterns, k, witness, pool)| {
            let dims: Vec<String> = VARS[..3]
                .iter()
                .zip(&patterns)
                .map(|(v, p)| power_dim(v, *p))
                .collect();
            // A witness of each variable's membership, now and then not.
            let chosen: Vec<String> = patterns
                .iter()
                .zip(&memberships)
                .zip(&witness)
                .zip(&pool)
                .map(|(((p, m), w), fallback)| {
                    let members: [&str; 4] = match *m {
                        "{domain: int, le: -1}" => ["-1", "-2", "-3", "2"],
                        "{domain: rat, gt: 0}" => ["1/2", "2", "3", "-1"],
                        "{domain: int}" => ["-2", "1", "2", "3"],
                        _ => ["1", "2", "3", "-1"],
                    };
                    let w: Rat = members[*w].parse().expect("a number atom");
                    power_dim_value(*p, &w, k).map_or(fallback.to_string(), |x| x.to_string())
                })
                .collect();
            let for_some: Vec<String> = VARS[..3]
                .iter()
                .zip(&memberships)
                .map(|(v, m)| format!("{v}: {m}"))
                .collect();
            let lets: Vec<String> = VARS[..3]
                .iter()
                .filter(|v| dims.iter().any(|d| names(d, &format!("s_{v}"))))
                .map(|v| format!("s_{v}: {{be: [$sub, {v}, 1], domain: int, ge: 0}}"))
                .collect();
            let mut text = String::from("contract:\n  params: {k: {domain: int}}\n");
            text.push_str(&format!("  for_some: {{{}}}\n", for_some.join(", ")));
            if !lets.is_empty() {
                text.push_str(&format!("  let: {{{}}}\n", lets.join(", ")));
            }
            text.push_str(&format!("  accepts: {{x: [{}]}}\n", dims.join(", ")));
            text.push_str("  yields: {y: [[$add, [$pow, [$abs, a], 0], [$pow, 2, 3]]]}\n");
            text.push_str(&format!("instances: {{i: {{k: {k}}}}}\ninvocations:\n"));
            text.push_str(&format!(
                "  g0: {{instance: i, shapes: {{x: [{}]}}}}\n",
                chosen.join(", ")
            ));
            text.push_str(&format!(
                "  g1: {{instance: i, shapes: {{x: [{}]}}}}\n",
                pool.join(", ")
            ));
            text
        })
}

/// The number of patterns [`undecided_dim`] writes.
const UNDECIDED_PATTERNS: usize = 9;

/// A dim that reads `h`, and `c` in a place an inversion of `h` may require
/// of it, with the constant `n`.
fn undecided_dim(
    pattern: usize,
    n: i64,
) -> String {
    match pattern {
        0 => "[$pow, h, c]".to_string(),
        1 => format!("[$sub, [$mul, h, [$add, c, {n}]], [$mul, 3, c]]"),
        2 => format!("[$add, [$mul, h, [$sub, c, {n}]], 20]"),
        3 => format!("[$ratio, [$add, c, {n}], h]"),
        4 => format!("[$pow, [$add, c, {n}], h]"),
        5 => "[$add, h, [$abs, c]]".to_string(),
        6 => format!("[$add, [$mul, h, [$ratio, 12, [$sub, c, {n}]]], 20]"),
        7 => format!("[$add, [$ratio, [$add, c, {n}], h], [$mul, -1, c], 2]"),
        _ => format!("[$add, [$mul, h, h], [$add, c, {n}]]"),
    }
}

/// A case of two variables: `c`, split by a piecewise dim, and `h`, read by
/// two dims in [`undecided_dim`]'s patterns, in shuffled order; and two
/// invocations of small values.
pub(crate) fn undecided() -> impl Strategy<Value = String> {
    (
        prop::sample::select(vec!["{domain: int}", "{domain: int, ge: -5, le: 5}"]),
        prop::sample::select(vec![
            "{domain: int, ge: 1}",
            "{domain: int}",
            "{domain: int, ge: 0}",
        ]),
        (0usize..3, 0i64..4),
        prop::collection::vec((0..UNDECIDED_PATTERNS, -3i64..5), 2),
        0usize..3,
        prop::collection::vec(prop::collection::vec(1i64..24, 3), 2),
    )
        .prop_map(|(mc, mh, (split, a), patterns, at, givens)| {
            let split = match split {
                0 => format!("[$abs, [$add, c, {a}]]"),
                1 => format!("[$abs, [$sub, [$mul, 2, c], {a}]]"),
                _ => format!("[$max, [$add, c, {a}], [$sub, {a}, c]]"),
            };
            let mut dims: Vec<String> = patterns
                .iter()
                .map(|(p, n)| undecided_dim(*p, *n))
                .collect();
            dims.insert(at, split);
            let mut text = format!(
                "contract:\n  for_some: {{c: {mc}, h: {mh}}}\n  accepts: {{x: [{}]}}\ninvocations:\n",
                dims.join(", ")
            );
            for (j, g) in givens.iter().enumerate() {
                let g: Vec<String> = g.iter().map(i64::to_string).collect();
                text.push_str(&format!("  g{j}: {{shapes: {{x: [{}]}}}}\n", g.join(", ")));
            }
            text
        })
}

/// A character for a label or a description: printable ASCII, YAML's
/// indicators and quotes among it, most of the time; else one past ASCII,
/// from two to four bytes in UTF-8, a combining mark, or a character that
/// YAML 1.1 readers take for a line break but the text rules allow.
fn text_char() -> impl Strategy<Value = char> {
    prop_oneof![
        12 => (0x20u32..0x7f).prop_map(|c| char::from_u32(c).unwrap()),
        2 => prop::sample::select(vec!['"', '\\', ':', '#', '\'', '-', '|', '>', '&', '*', ' ']),
        2 => (0xa0u32..0x100).prop_map(|c| char::from_u32(c).unwrap()),
        1 => (0x391u32..0x3ca).prop_map(|c| char::from_u32(c).unwrap()),
        1 => (0x300u32..0x370).prop_map(|c| char::from_u32(c).unwrap()),
        1 => (0x4e00u32..0x5000).prop_map(|c| char::from_u32(c).unwrap()),
        1 => (0x1f600u32..0x1f650).prop_map(|c| char::from_u32(c).unwrap()),
        1 => prop::sample::select(vec!['≥', '∑', '\u{2028}', '\u{2029}', '\u{feff}', '\u{e000}']),
    ]
}

/// A control character by the text rules: U+0000 to U+001F, or U+007F to
/// U+009F.
fn control_char() -> impl Strategy<Value = char> {
    prop_oneof![
        (0u32..0x20).prop_map(|c| char::from_u32(c).unwrap()),
        (0x7fu32..0xa0).prop_map(|c| char::from_u32(c).unwrap()),
    ]
}

/// A label that keeps the text rules: up to 80 characters, past ASCII
/// now and then, with no control character.
pub(crate) fn label() -> impl Strategy<Value = String> {
    prop_oneof![
        3 => prop::collection::vec(text_char(), 0..=20),
        1 => prop::collection::vec(text_char(), 70..=80),
    ]
    .prop_map(|cs| cs.into_iter().collect())
}

/// A description that keeps the text rules: up to six lines, some of them
/// empty, with a line feed at the end or not, and no other control
/// character.
pub(crate) fn description() -> impl Strategy<Value = String> {
    (
        prop::collection::vec(prop::collection::vec(text_char(), 0..30), 0..=6),
        0usize..3,
    )
        .prop_map(|(lines, ends)| {
            let lines: Vec<String> = lines.into_iter().map(|l| l.into_iter().collect()).collect();
            let mut text = lines.join("\n");
            text.push_str(&"\n".repeat(ends));
            text
        })
}

/// A string that breaks the text rules for a label: past 80 characters, or
/// with a control character, the line feed among them.
pub(crate) fn bad_label() -> impl Strategy<Value = String> {
    prop_oneof![
        prop::collection::vec(text_char(), 81..=100).prop_map(|cs| cs.into_iter().collect()),
        with_control(label(), control_char().boxed()),
    ]
}

/// A string that breaks the text rules for a description: a control
/// character other than the line feed.
pub(crate) fn bad_description() -> impl Strategy<Value = String> {
    with_control(
        description(),
        control_char()
            .prop_filter("not the line feed", |c| *c != '\n')
            .boxed(),
    )
}

/// A string from `text` with a character from `control` put in at some
/// place.
fn with_control(
    text: impl Strategy<Value = String>,
    control: BoxedStrategy<char>,
) -> impl Strategy<Value = String> {
    (text, control, any::<prop::sample::Index>()).prop_map(|(text, c, at)| {
        let mut cs: Vec<char> = text.chars().collect();
        let at = at.index(cs.len() + 1);
        cs.insert(at, c);
        cs.into_iter().collect()
    })
}

/// Whether a character is escaped in a double-quoted scalar: it is not
/// printable as written, or a YAML 1.1 reader takes it for a line break.
fn is_escaped(c: char) -> bool {
    matches!(
        c,
        '\u{0}'..='\u{1f}' | '\u{7f}'..='\u{9f}' | '\u{2028}' | '\u{2029}' | '\u{feff}'
    )
}

/// A string as a YAML double-quoted scalar, with each character that
/// [`is_escaped`] escaped.
pub(crate) fn quoted(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            c if is_escaped(c) => out.push_str(&format!("\\u{:04X}", u32::from(c))),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// A description as the value of a key at `indent` spaces: a literal block
/// scalar where one reads back the same, else a double-quoted scalar.
fn description_value(
    text: &str,
    indent: usize,
) -> String {
    let body = text.trim_end_matches('\n');
    // A literal block's indentation is its first line's that is not empty,
    // and a line of spaces alone is read as empty.
    let literal = body
        .split('\n')
        .find(|l| !l.is_empty())
        .is_some_and(|first| !first.starts_with(' '))
        && body
            .split('\n')
            .all(|l| l.is_empty() || l.chars().any(|c| c != ' '))
        && !text.contains(|c| c != '\n' && is_escaped(c));
    if !literal {
        return format!(" {}", quoted(text));
    }
    let chomp = match text.len() - body.len() {
        0 => "-",
        1 => "",
        _ => "+",
    };
    let pad = " ".repeat(indent + 2);
    let mut out = format!(" |{chomp}\n");
    for (i, line) in text.split('\n').enumerate() {
        // The text's last split is the empty string after its last line
        // feed, or its last line when there is none.
        if i > 0 {
            out.push('\n');
        }
        if !line.is_empty() {
            out.push_str(&pad);
            out.push_str(line);
        }
    }
    if !text.ends_with('\n') {
        out.push('\n');
    }
    out
}

/// A contract's `name`, `label` and `description`, each given or not, with
/// the lines that write them first in `contract`.
#[derive(Clone, Debug)]
pub(crate) struct Described {
    /// `name`.
    pub name: Option<String>,
    /// `label`.
    pub label: Option<String>,
    /// `description`.
    pub description: Option<String>,
}

impl Described {
    /// The keys' lines, at two spaces, as a case's `contract` holds them.
    pub fn lines(&self) -> String {
        let mut out = String::new();
        if let Some(n) = &self.name {
            out.push_str(&format!("  name: {n}\n"));
        }
        if let Some(l) = &self.label {
            out.push_str(&format!("  label: {}\n", quoted(l)));
        }
        if let Some(d) = &self.description {
            out.push_str(&format!("  description:{}", description_value(d, 2)));
            if !out.ends_with('\n') {
                out.push('\n');
            }
        }
        out
    }

    /// A case's text with these keys put first in its contract.
    pub fn in_case(
        &self,
        text: &str,
    ) -> String {
        let rest = text
            .strip_prefix("contract:\n")
            .expect("a generated case starts with its contract");
        format!("contract:\n{}{rest}", self.lines())
    }
}

/// A name for a contract: a `name` that is not reserved.
fn contract_name() -> impl Strategy<Value = String> {
    "[a-z][a-z0-9]{0,5}(_[a-z0-9]{1,3}){0,2}"
        .prop_filter("not reserved", |n| !crate::expr::is_reserved(n))
}

/// A contract's `name`, `label` and `description` that keep the rules, each
/// given or not.
pub(crate) fn described() -> impl Strategy<Value = Described> {
    (
        prop::option::of(contract_name()),
        prop::option::of(label()),
        prop::option::of(description()),
    )
        .prop_map(|(name, label, description)| Described {
            name,
            label,
            description,
        })
}

#[cfg(test)]
mod tests {
    use proptest::{
        strategy::ValueTree,
        test_runner::TestRunner,
    };

    use super::*;
    use crate::{
        determine::{
            Determination,
            determine,
        },
        eval::Evaluator,
        process::{
            InstanceOutcome,
            InvocationOutcome,
            ProcessInvocation,
            ProcessTemplate,
            TargetConfig,
        },
        profile::{
            Level,
            Profile,
        },
        rational::Rat,
        read::read_case,
        resolve::resolve_case,
        result::run_case,
    };

    /// The text generators' coverage: of a fixed sample, enough labels are
    /// past ASCII and near 80 characters, and enough descriptions are over
    /// several lines and written as literal block scalars, under each
    /// chomping, or as double-quoted ones.
    #[test]
    fn the_text_generators_cover_each_form() {
        let mut runner = TestRunner::deterministic();
        let (mut wide, mut long) = (0, 0);
        for _ in 0..1000 {
            let l = label().new_tree(&mut runner).unwrap().current();
            let n = l.chars().count();
            assert!(n <= 80, "{l}");
            wide += usize::from(!l.is_ascii());
            long += usize::from(n >= 70);
        }
        assert!(wide >= 300 && long >= 150, "{wide} {long}");
        let mut forms = std::collections::BTreeMap::new();
        let mut lines = 0;
        for _ in 0..1000 {
            let d = description().new_tree(&mut runner).unwrap().current();
            lines += usize::from(d.trim_end_matches('\n').contains('\n'));
            let written = description_value(&d, 2);
            let form = written.split('\n').next().unwrap().trim().to_string();
            let form = if form.starts_with('"') {
                "\"".to_string()
            } else {
                form
            };
            *forms.entry(form).or_insert(0) += 1;
        }
        assert!(lines >= 400, "{lines}");
        for form in ["|", "|-", "|+", "\""] {
            assert!(forms.get(form).copied().unwrap_or(0) >= 50, "{forms:?}");
        }
    }

    /// The piecewise generator's coverage: of a fixed sample, enough
    /// contracts split into cases, some are beyond L4, enough instances drop
    /// a case, and enough calls are accepted, rejected as ambiguous, and
    /// rejected with a `cases` failure, for the laws over it to say
    /// something.
    #[test]
    fn the_piecewise_generator_covers_each_outcome() {
        use crate::process::Rejection;
        let mut runner = TestRunner::deterministic();
        let (mut split, mut beyond, mut dropped, mut accepted, mut ambiguous, mut cases) =
            (0, 0, 0, 0, 0, 0);
        for _ in 0..1000 {
            let text = piecewise().new_tree(&mut runner).unwrap().current();
            let c = read_case(&text).unwrap();
            let resolved = resolve_case(&c).unwrap();
            let t = ProcessTemplate::compile(
                c.contract.clone(),
                resolved.system.clone(),
                &Profile::of_level(Level::L4),
                TargetConfig::default(),
            );
            let n = match t.determination() {
                Determination::Solvable(s) => s.cases.len(),
                Determination::BeyondProfile { .. } => {
                    beyond += 1;
                    continue;
                }
                _ => continue,
            };
            if n > 1 {
                split += 1;
            }
            let params = resolved.instances.as_ref().unwrap()[0]
                .values
                .clone()
                .unwrap();
            let InstanceOutcome::Instantiated(i) = t.instantiate(params) else {
                continue;
            };
            if i.live().len() < n {
                dropped += 1;
            }
            for inv in &resolved.invocations {
                match i.invoke(&ProcessInvocation {
                    shapes: inv.shapes.clone(),
                }) {
                    Some(InvocationOutcome::Accepted(_)) => accepted += 1,
                    Some(InvocationOutcome::Rejected(Rejection::Cases { .. })) => cases += 1,
                    Some(InvocationOutcome::Rejected(Rejection::Reported(fs)))
                        if fs.iter().any(|f| {
                            f.check == crate::eval::Check::Determinacy
                                && f.at.to_string().starts_with("accepts")
                        }) =>
                    {
                        ambiguous += 1
                    }
                    _ => {}
                }
            }
        }
        let counts = (split, beyond, dropped, accepted, ambiguous, cases);
        assert!(split >= 300, "{counts:?}");
        assert!(beyond >= 5, "{counts:?}");
        assert!(dropped >= 50, "{counts:?}");
        assert!(accepted >= 100, "{counts:?}");
        assert!(ambiguous >= 20, "{counts:?}");
        assert!(cases >= 20, "{counts:?}");
        eprintln!("piecewise coverage: {counts:?}");
    }

    /// The power generator's coverage: of a fixed sample, enough contracts
    /// are solved at L5 that L4 is not, some are beyond L5, enough instances
    /// leave a variable free, and enough calls are accepted, and rejected
    /// with `inverse`, for the laws over it to say something.
    #[test]
    fn the_power_generator_covers_each_outcome() {
        use crate::process::Rejection;
        let mut runner = TestRunner::deterministic();
        let (mut l5_only, mut beyond, mut unsolvable, mut accepted, mut inverse) = (0, 0, 0, 0, 0);
        for _ in 0..1000 {
            let text = powers().new_tree(&mut runner).unwrap().current();
            let c = read_case(&text).unwrap();
            let resolved = resolve_case(&c).unwrap();
            let compile = |level| {
                ProcessTemplate::compile(
                    c.contract.clone(),
                    resolved.system.clone(),
                    &Profile::of_level(level),
                    TargetConfig::default(),
                )
            };
            let t = compile(Level::L5);
            match t.determination() {
                Determination::Solvable(_) => {
                    if !matches!(
                        compile(Level::L4).determination(),
                        Determination::Solvable(_)
                    ) {
                        l5_only += 1;
                    }
                }
                Determination::BeyondProfile { .. } => {
                    beyond += 1;
                    continue;
                }
                _ => continue,
            }
            let params = resolved.instances.as_ref().unwrap()[0]
                .values
                .clone()
                .unwrap();
            let i = match t.instantiate(params) {
                InstanceOutcome::Instantiated(i) => i,
                InstanceOutcome::Unsolvable { .. } => {
                    unsolvable += 1;
                    continue;
                }
                _ => continue,
            };
            for inv in &resolved.invocations {
                match i.invoke(&ProcessInvocation {
                    shapes: inv.shapes.clone(),
                }) {
                    Some(InvocationOutcome::Accepted(_)) => accepted += 1,
                    Some(InvocationOutcome::Rejected(Rejection::Reported(fs)))
                        if fs.iter().any(|f| f.check == crate::eval::Check::Inverse) =>
                    {
                        inverse += 1
                    }
                    _ => {}
                }
            }
        }
        let counts = (l5_only, beyond, unsolvable, accepted, inverse);
        assert!(l5_only >= 500, "{counts:?}");
        assert!(beyond >= 50, "{counts:?}");
        assert!(unsolvable >= 50, "{counts:?}");
        assert!(accepted >= 100, "{counts:?}");
        assert!(inverse >= 200, "{counts:?}");
        eprintln!("power coverage: {counts:?}");
    }

    /// The generator's coverage: of a fixed sample, enough cases are valid,
    /// solved at L0, solved only from L1, undetermined at L1, and accepted
    /// at L1 with an inversion, for the laws over it to say something.
    #[test]
    fn the_generator_covers_each_outcome() {
        let mut runner = TestRunner::deterministic();
        let (mut valid, mut l0, mut l1_only, mut undetermined, mut accepted) = (0, 0, 0, 0, 0);
        for _ in 0..1000 {
            let text = case().new_tree(&mut runner).unwrap().current();
            let Ok(c) = read_case(&text) else { continue };
            let Ok(resolved) = resolve_case(&c) else {
                continue;
            };
            valid += 1;
            let sys = resolved.system;
            let at_l0 = determine(&sys, &Profile::of_level(Level::L0));
            let at_l1 = determine(&sys, &Profile::of_level(Level::L1));
            match (&at_l0, &at_l1) {
                (Determination::Solvable(_), _) => l0 += 1,
                (_, Determination::Solvable(_)) => {
                    l1_only += 1;
                    let doc = run_case(&text, &Profile::of_level(Level::L1));
                    if doc.to_yaml().contains("outcome: accepted") {
                        accepted += 1;
                    }
                }
                (_, Determination::Undetermined { .. }) => undetermined += 1,
                _ => {}
            }
        }
        let counts = (valid, l0, l1_only, undetermined, accepted);
        assert!(valid >= 500, "{counts:?}");
        assert!(l0 >= 50, "{counts:?}");
        assert!(l1_only >= 50, "{counts:?}");
        assert!(undetermined >= 20, "{counts:?}");
        assert!(accepted >= 10, "{counts:?}");
        eprintln!("coverage (valid, l0, l1_only, undetermined, accepted): {counts:?}");
    }

    /// The division generator's coverage: of a fixed sample, enough cases
    /// are solved at L3 but not at L2, with parts bound with their dividends,
    /// by inversion, and in blocks, and variables bound by defining
    /// equations; enough are beyond L3, needing `propagate`; and enough calls
    /// with the given values of a witness are accepted, for the laws over it
    /// to say something.
    #[test]
    fn the_division_generator_covers_each_binding() {
        use crate::{
            eval::Def,
            profile::Extension,
            system::{
                Equation,
                Unknown,
            },
        };
        #[derive(Debug, Default)]
        struct Counts {
            valid: usize,
            l3_only: usize,
            with_dividend: usize,
            part_inverse: usize,
            var_defining: usize,
            block_parts: usize,
            propagate: usize,
            accepted: usize,
        }
        let mut n = Counts::default();
        let mut runner = TestRunner::deterministic();
        for _ in 0..1000 {
            let text = quasi().new_tree(&mut runner).unwrap().current();
            let Ok(c) = read_case(&text) else { continue };
            let Ok(resolved) = resolve_case(&c) else {
                continue;
            };
            n.valid += 1;
            let sys = resolved.system;
            let at_l2 = determine(&sys, &Profile::of_level(Level::L2));
            match determine(&sys, &Profile::of_level(Level::L3)) {
                Determination::Solvable(r) => {
                    let r = r.unsplit().expect("the determination splits nothing");
                    if !matches!(at_l2, Determination::Solvable(_)) {
                        n.l3_only += 1;
                    }
                    let parts = r.defs.parts.iter().flatten();
                    n.with_dividend += parts
                        .clone()
                        .filter(|d| matches!(d, Def::WithDividend(_)))
                        .count();
                    n.part_inverse += parts
                        .clone()
                        .filter(|d| matches!(d, Def::Inverse(_)))
                        .count();
                    n.var_defining += r
                        .defs
                        .vars
                        .iter()
                        .filter(|d| matches!(d.equation(), Some(Equation::Defining(_))))
                        .count();
                    n.block_parts += r
                        .blocks
                        .iter()
                        .filter(|b| b.unknowns.iter().any(|u| matches!(u, Unknown::Part(..))))
                        .count();
                    // The given values of a witness, invoked.
                    let params = resolved.instances.as_ref().unwrap()[0]
                        .values
                        .clone()
                        .unwrap();
                    let witness: Vec<Rat> = [7, 13, 29].into_iter().map(Rat::from).collect();
                    let mut ev = Evaluator::with_witness(&sys, &params, &witness);
                    let dims = sys.accepts[0]
                        .dims
                        .iter()
                        .map(|d| ev.term(d.term).value)
                        .collect::<Option<Vec<Rat>>>();
                    let t = ProcessTemplate::compile(
                        c.contract,
                        sys.clone(),
                        &Profile::of_level(Level::L3),
                        TargetConfig::default(),
                    );
                    if let (Some(dims), InstanceOutcome::Instantiated(i)) =
                        (dims, t.instantiate(params))
                        && matches!(
                            i.invoke(&ProcessInvocation { shapes: vec![dims] }),
                            Some(InvocationOutcome::Accepted(_))
                        )
                    {
                        n.accepted += 1;
                    }
                }
                Determination::BeyondProfile { needs, .. }
                    if needs.extensions().any(|e| e == Extension::Propagate) =>
                {
                    n.propagate += 1;
                }
                _ => {}
            }
        }
        assert!(n.valid >= 900, "{n:?}");
        assert!(n.l3_only >= 200, "{n:?}");
        assert!(n.with_dividend >= 100, "{n:?}");
        assert!(n.part_inverse >= 200, "{n:?}");
        assert!(n.var_defining >= 200, "{n:?}");
        assert!(n.block_parts >= 30, "{n:?}");
        assert!(n.propagate >= 50, "{n:?}");
        assert!(n.accepted >= 50, "{n:?}");
        eprintln!("coverage: {n:?}");
    }

    /// The block generator's coverage: of a fixed sample, enough cases are
    /// solved at L2 with blocks, among them blocks whose coefficients are
    /// constant, known at instantiate, and known at the call, and enough
    /// invocations are accepted, for the laws over it to say something.
    #[test]
    fn the_block_generator_covers_each_stage() {
        let mut runner = TestRunner::deterministic();
        let (mut solvable, mut constant, mut parameter, mut call, mut accepted) = (0, 0, 0, 0, 0);
        for _ in 0..1000 {
            let text = blocks().new_tree(&mut runner).unwrap().current();
            let Ok(c) = read_case(&text) else { continue };
            let Ok(resolved) = resolve_case(&c) else {
                continue;
            };
            let sys = resolved.system;
            let Determination::Solvable(r) = determine(&sys, &Profile::of_level(Level::L2)) else {
                continue;
            };
            let r = r.unsplit().expect("the determination splits nothing");
            solvable += 1;
            for b in &r.blocks {
                match b.stage {
                    crate::system::BindingTime::Constant => constant += 1,
                    crate::system::BindingTime::Parameter => parameter += 1,
                    crate::system::BindingTime::Call => call += 1,
                }
            }
            // The given values of a witness, invoked.
            let params = resolved.instances.as_ref().unwrap()[0]
                .values
                .clone()
                .unwrap();
            let witness: Vec<Rat> = (1..=4).map(Rat::from).collect();
            let mut ev = Evaluator::with_witness(&sys, &params, &witness);
            let Some(dims) = sys.accepts[0]
                .dims
                .iter()
                .map(|d| ev.term(d.term).value)
                .collect::<Option<Vec<Rat>>>()
            else {
                continue;
            };
            let t = ProcessTemplate::compile(
                c.contract,
                sys.clone(),
                &Profile::of_level(Level::L2),
                TargetConfig::default(),
            );
            if let InstanceOutcome::Instantiated(i) = t.instantiate(params)
                && !r.blocks.is_empty()
                && matches!(
                    i.invoke(&ProcessInvocation { shapes: vec![dims] }),
                    Some(InvocationOutcome::Accepted(_))
                )
            {
                accepted += 1;
            }
        }
        let counts = (solvable, constant, parameter, call, accepted);
        assert!(solvable >= 200, "{counts:?}");
        assert!(constant >= 50, "{counts:?}");
        assert!(parameter >= 50, "{counts:?}");
        assert!(call >= 20, "{counts:?}");
        assert!(accepted >= 30, "{counts:?}");
        eprintln!("coverage (solvable, constant, parameter, call, accepted): {counts:?}");
    }
}
