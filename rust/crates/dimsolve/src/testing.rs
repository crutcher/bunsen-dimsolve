//! Shared test helpers: random contracts over L0's operators, as case text.
//!
//! [`case`] generates a case whose contract has up to four variables, an
//! optional parameter `k`, one accepted shape `x` of one to four dims, up to
//! two equality rules, one yielded dim, and two invocations. Its dims are
//! variables alone or expressions of `+`, `-`, `neg`, `*` and `/` over the
//! variables, small constants and `k`, so some are solved at L0, some need
//! inversion, some are undetermined or need a block, and some are invalid.
//!
//! [`triangular`] generates a case that L1 always solves: each variable is
//! read once by its own equation, inside steps that L1 inverts.
//!
//! [`blocks`] generates a case of affine equations, solved together at L2:
//! sums of the variables, each scaled by a constant, the parameter, or a
//! variable read directly, so that some blocks' coefficients are constant,
//! some are known at instantiate, and some at the call. [`wide_blocks`] gives
//! such cases with given values near the bound now and then.

use proptest::prelude::*;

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
            (inner.clone(), inner.clone()).prop_map(|(a, b)| format!("(+ {a} {b})")),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| format!("(- {a} {b})")),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| format!("(* {a} {b})")),
            (inner.clone(), inner.clone()).prop_map(|(a, b)| format!("(/ {a} {b})")),
            inner.prop_map(|a| format!("(neg {a})")),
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
            .prop_map(|(v, e)| format!("(= {v} {e})")),
        (expr(with_param), expr(with_param)).prop_map(|(a, b)| format!("(= {a} {b})")),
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

/// An expression that reads `v` once, inside up to three steps of `+`, `-`,
/// `neg`, `*` and `/`, with every other operand a factor of earlier
/// variables, constants and `k`.
fn wrapped(
    v: &'static str,
    earlier: Vec<&'static str>,
) -> impl Strategy<Value = String> {
    prop::collection::vec((0usize..7, factor(earlier)), 0..=3).prop_map(move |steps| {
        steps
            .into_iter()
            .fold(v.to_string(), |x, (op, f)| match op {
                0 => format!("(+ {x} {f})"),
                1 => format!("(- {f} {x})"),
                2 => format!("(- {x} {f})"),
                3 => format!("(* {f} {x})"),
                4 => format!("(/ {x} {f})"),
                5 => format!("(/ {f} {x})"),
                _ => format!("(neg {x})"),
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
                    rules.push(format!("r{i}: (= {x} {e})"));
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
            text.push_str(&format!("  yields: {{y: [(+ a b c d)]}}\ninstances: {{i: {{k: {k}}}}}\n"));
            text
        },
    )
}

/// A coefficient of an affine term: a constant, the parameter `k`, a sum
/// over it, or `d`, which a case may read directly.
fn coefficient() -> impl Strategy<Value = String> {
    prop::sample::select(vec!["2", "-1", "3", "1/2", "k", "(+ k 1)", "d"]).prop_map(String::from)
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
            1 => format!("(* {c} {v})"),
            2 => format!("(* {v} {c})"),
            3 => format!("(/ {v} {c})"),
            _ => format!("(neg {v})"),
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
                format!("(+ {})", terms.join(" "))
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
                text.push_str(&format!("  rules: {{r0: (= {l} {r})}}\n"));
            }
            text.push_str(&format!("  accepts: {{x: [{}]}}\n", dims.join(", ")));
            text.push_str("  yields: {y: [(+ (* a a) (* b b) (* c c) (* d d) 1)]}\n");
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
            solvable += 1;
            for b in &r.blocks {
                match b.stage {
                    crate::system::BindingTime::Constant => constant += 1,
                    crate::system::BindingTime::Parameter => parameter += 1,
                    crate::system::BindingTime::Call => call += 1,
                }
            }
            // The given values of a witness, invoked.
            let params = resolved.instances.as_ref().unwrap()[0].values.clone();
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
