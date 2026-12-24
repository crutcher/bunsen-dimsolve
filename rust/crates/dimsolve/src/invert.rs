//! Triangular inversion: how an equation defines an unknown at L1.
//!
//! An equation **defines** an unknown when the unknown occurs in it once,
//! counting through syms; every other variable it reads is bound; and each
//! operator on the way down from the equation's side to the unknown can be
//! inverted for it (`spec/levels.md`, L1). [`try_define`] finds that way down,
//! as an [`Inversion`]: the equation, the value its side must take (its
//! [`Target`]), and each [`Descent`] step.
//!
//! Each step inverts `$add`, `$sub` and `$neg` always; `$mul` when every other
//! factor is nonzero; `$ratio` with the unknown in the numerator when the
//! divisor is nonzero, and with the unknown in the divisor when the numerator
//! is nonzero, and the value the quotient must take is nonzero too. Each
//! "nonzero" is decided at the binding time of what it reads (`spec/stages.md`,
//! rule 1):
//!
//! - **constant:** a zero means the equation never defines the unknown, so
//!   [`try_define`] gives `None`;
//! - **parameter:** an other factor or a numerator is a determinacy condition,
//!   [`Inversion::conditions`], checked at instantiate; a quotient's value
//!   makes the instance vacuous ([`crate::process`]);
//! - **call:** the evaluator checks it as it inverts
//!   ([`Evaluator::invert`](crate::eval::Evaluator::invert)).
//!
//! The divisor of `$ratio` is the operator's own requirement: over parameters
//! an implied rule, at a call a call requirement, both from resolve. It is
//! never a determinacy condition.
//!
//! From L3 the unknown may be an opened division's quotient or remainder
//! ([`Unknown::Part`]): the way down then ends at a term of the division that
//! gives it, and a `$ceil`'s quotient is the negation of that term's value. A
//! defining equation `e = c·k + m` defines a variable of its dividend `e`,
//! with `c·k + m` as its [`Target`].

use crate::{
    eval::Evaluator,
    expr::{
        Op,
        Rel,
    },
    membership::Membership,
    rational::Rat,
    system::{
        BindingTime,
        DimRef,
        DivId,
        Equation,
        NameRef,
        Operand,
        Requirement,
        System,
        TermId,
        TermKind,
        Unknown,
    },
};

/// The value an inverted side must take: a given dim's, the rule's other
/// side's, or a defining equation's `c·k + m`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Target {
    /// The given value of an accepted dim.
    Given(DimRef),
    /// The other side of an equality rule.
    Term(TermId),
    /// The divisor times the quotient, plus the remainder, of a division whose
    /// defining equation is inverted for a variable of its dividend; negated
    /// when the division's first term is a `$ceil`, whose written argument is
    /// the dividend's negation.
    Division(DivId),
}

/// One step on the way down: an operator's term, through syms, and which of
/// its arguments holds the unknown.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Descent {
    /// The operator's term: `$add`, `$sub`, `$neg`, `$mul` or `$ratio`.
    pub term: TermId,
    /// The index of the argument the unknown is in.
    pub arg: usize,
}

/// How an equation defines its unknown: the value its side must take, and the
/// steps down from the side to the unknown.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Inversion {
    /// The equation.
    pub equation: Equation,
    /// The unknown it defines.
    pub unknown: Unknown,
    /// The value its side must take.
    pub target: Target,
    /// The steps, from the side down to the unknown, each through syms. None
    /// when the side is the unknown itself.
    pub steps: Vec<Descent>,
    /// Whether the unknown is the negation of the value at the end of the way
    /// down: a quotient reached at a `$ceil`.
    pub negated: bool,
}

/// The value one step gives the argument holding the unknown, from the value
/// the step's term must take and the other arguments' values, in order.
/// `None` where a division by zero leaves it none.
///
/// ```
/// use dimsolve::{
///     expr::Op,
///     invert::step_value,
///     rational::Rat,
/// };
///
/// let r = Rat::from;
/// // [$sub, 10, u] = 4 gives u = 6.
/// assert_eq!(step_value(Op::Sub, 1, &r(4), &[r(10)]), Some(r(6)));
/// // [$mul, u, 3, 2] = 12 gives u = 2.
/// assert_eq!(step_value(Op::Mul, 0, &r(12), &[r(3), r(2)]), Some(r(2)));
/// // [$ratio, 6, u] = 3 gives u = 2; [$ratio, 6, u] = 0 gives none.
/// assert_eq!(step_value(Op::Ratio, 1, &r(3), &[r(6)]), Some(r(2)));
/// assert_eq!(step_value(Op::Ratio, 1, &r(0), &[r(6)]), None);
/// ```
pub fn step_value(
    op: Op,
    arg: usize,
    target: &Rat,
    others: &[Rat],
) -> Option<Rat> {
    match (op, arg) {
        (Op::Add, _) => Some(others.iter().fold(target.clone(), |acc, o| acc - o.clone())),
        (Op::Sub, 0) => Some(target.clone() + others[0].clone()),
        (Op::Sub, _) => Some(others[0].clone() - target.clone()),
        (Op::Neg, _) => Some(-target.clone()),
        (Op::Mul, _) => {
            let product = others.iter().fold(Rat::one(), |acc, o| acc * o.clone());
            target.checked_div(&product)
        }
        (Op::Ratio, 0) => (!others[0].is_zero()).then(|| target.clone() * others[0].clone()),
        (Op::Ratio, _) => others[0].checked_div(target),
        _ => None,
    }
}

/// The partial results a step through a `$add` or a `$mul` of more than two
/// arguments goes through (`spec/stages.md`, Values past the bound), with the
/// unknown in argument `arg`, from the value the step's term must take and the
/// other arguments' values, in order. The partials are taken from the left:
/// the first, from the top down to the unknown's, each from the one above by
/// undoing the argument to its right; the second, those to the unknown's
/// left, taken forward. Empty for any other step; `None` where a division by
/// zero leaves a partial none.
///
/// ```
/// use dimsolve::{
///     invert::step_partials,
///     rational::Rat,
///     expr::Op,
/// };
///
/// let r = Rat::from;
/// // [$add, x, a, b] = 10, with a = 3 and b = 4: the partial x + a is 10 − 4.
/// assert_eq!(
///     step_partials(Op::Add, 0, &r(10), &[r(3), r(4)]),
///     Some((vec![r(6)], vec![]))
/// );
/// // [$add, a, b, x, c] = 10: a + b + x is 10 − c, and a + b is taken forward.
/// assert_eq!(
///     step_partials(Op::Add, 2, &r(10), &[r(1), r(2), r(3)]),
///     Some((vec![r(7)], vec![r(3)]))
/// );
/// // Two arguments have no partial results.
/// assert_eq!(
///     step_partials(Op::Mul, 1, &r(12), &[r(3)]),
///     Some((vec![], vec![]))
/// );
/// ```
pub fn step_partials(
    op: Op,
    arg: usize,
    target: &Rat,
    others: &[Rat],
) -> Option<(Vec<Rat>, Vec<Rat>)> {
    if !matches!(op, Op::Add | Op::Mul) {
        return Some((vec![], vec![]));
    }
    let (left, right) = others.split_at(arg);
    // Down from the top: the partial of the arguments up to index j − 1 is the
    // partial up to j with argument j undone. Index 0 is an argument, not a
    // partial.
    let mut down = Vec::new();
    let mut v = target.clone();
    for (idx, a) in right.iter().enumerate().rev() {
        let j = arg + 1 + idx;
        v = match op {
            Op::Add => v - a.clone(),
            _ => v.checked_div(a)?,
        };
        if j > 1 {
            down.push(v.clone());
        }
    }
    let mut forward = Vec::new();
    if let Some((first, rest)) = left.split_first() {
        let mut acc = first.clone();
        for a in rest {
            acc = match op {
                Op::Add => acc + a.clone(),
                _ => acc * a.clone(),
            };
            forward.push(acc.clone());
        }
    }
    Some((down, forward))
}

/// Whether an operator can be inverted at L1: those L0 introduces.
fn invertible(op: Op) -> bool {
    matches!(op, Op::Add | Op::Sub | Op::Neg | Op::Mul | Op::Ratio)
}

/// The operands one step requires nonzero, apart from the quotient: the other
/// factors of `$mul`, the divisor of `$ratio` with the unknown in the
/// numerator, or the numerator with the unknown in the divisor.
pub(crate) fn nonzero_operands(
    sys: &System,
    step: Descent,
) -> Vec<TermId> {
    let TermKind::Op(op, args) = &sys.term(step.term).kind else {
        return vec![];
    };
    match op {
        Op::Mul | Op::Ratio => args
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != step.arg)
            .map(|(_, a)| *a)
            .collect(),
        _ => vec![],
    }
}

/// Whether a step has the unknown in a divisor, so the value its quotient must
/// take must be nonzero.
pub(crate) fn in_divisor(
    sys: &System,
    step: Descent,
) -> bool {
    matches!(sys.term(step.term).kind, TermKind::Op(Op::Ratio, _)) && step.arg == 1
}

/// Finds how an equation defines an unknown, when it does: the unknown occurs
/// in it once, counting through syms; every other unknown it reads is bound;
/// and each operator on the way down can be inverted, with no requirement
/// failing of a constant. A defining equation defines only a variable of its
/// dividend this way.
///
/// ```
/// use dimsolve::{
///     invert::try_define,
///     read::read_case,
///     resolve::resolve_case,
///     system::{
///         Equation,
///         Unknown,
///         VarId,
///     },
/// };
///
/// let case = read_case(
///     "contract: {params: {tile: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}},
///                 accepts: {a: [[$add, [$mul, h, tile], 2], [$mul, w, 0], [$add, h, h]]}}\ninstances: {}",
/// )
/// .unwrap();
/// let sys = resolve_case(&case).unwrap().system;
/// let eqs = sys.equations();
/// let (h, w) = (Unknown::Var(VarId(0)), Unknown::Var(VarId(1)));
/// let inv = try_define(&sys, eqs[0], h, |_| true).unwrap();
/// assert_eq!(inv.steps.len(), 2);
/// assert_eq!(inv.conditions(&sys)[0].at.to_string(), "accepts.a[0].$add[0].$mul[1]");
/// // A constant other factor of 0: never defines w.
/// assert!(try_define(&sys, eqs[1], w, |_| true).is_none());
/// // h occurs twice.
/// assert!(try_define(&sys, eqs[2], h, |_| true).is_none());
/// // w is not bound.
/// assert!(try_define(&sys, eqs[0], h, |v| v != w).is_some());
/// ```
///
/// From L3, a term of an opened division gives its quotient or remainder:
///
/// ```
/// use dimsolve::{
///     invert::try_define,
///     read::read_case,
///     resolve::resolve_case,
///     system::{
///         DivId,
///         Equation,
///         Part,
///         Unknown,
///         VarId,
///     },
/// };
///
/// let case = read_case(
///     "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, [$ceil, [$ratio, h, 2]], w], w]}}",
/// )
/// .unwrap();
/// let sys = resolve_case(&case).unwrap().system;
/// let k = Unknown::Part(DivId(0), Part::Quotient);
/// let inv = try_define(&sys, sys.equations()[0], k, |_| true).unwrap();
/// assert!(inv.negated);
/// // The defining equation, [$neg, [$ratio, h, 2]] = k + m, defines h.
/// let inv = try_define(&sys, Equation::Defining(DivId(0)), Unknown::Var(VarId(0)), |_| true).unwrap();
/// assert_eq!(inv.steps.len(), 1);
/// ```
pub fn try_define(
    sys: &System,
    equation: Equation,
    unknown: Unknown,
    bound: impl Fn(Unknown) -> bool,
) -> Option<Inversion> {
    let (side, target) = match equation {
        Equation::Dim(d) => (sys.accepts[d.shape.0].dims[d.index].term, Target::Given(d)),
        Equation::Rule(r) => {
            let rel = &sys.rules[r.0].relation;
            if rel.rel != Rel::Eq {
                return None;
            }
            if sys.occurrences(rel.lhs, unknown) > 0 {
                (rel.lhs, Target::Term(rel.rhs))
            } else {
                (rel.rhs, Target::Term(rel.lhs))
            }
        }
        Equation::Defining(d) => {
            if matches!(unknown, Unknown::Part(e, _) if e == d) {
                return None;
            }
            (sys.divisions[d.0].dividend, Target::Division(d))
        }
    };
    let total: usize = sys
        .equation_terms(equation)
        .into_iter()
        .map(|t| sys.occurrences(t, unknown))
        .sum();
    if total != 1 {
        return None;
    }
    if !sys
        .equation_unknowns(equation)
        .into_iter()
        .all(|v| v == unknown || bound(v))
    {
        return None;
    }
    // The constant evaluator decides the requirements over constants, and the
    // target's value while it is constant.
    let mut consts = Evaluator::constant(sys);
    let mut target_const: Option<Rat> = match target {
        Target::Term(t) if sys.term(t).bt == BindingTime::Constant => consts.term(t).value,
        _ => None,
    };
    let mut steps = Vec::new();
    let mut node = sys.through_syms(side);
    let negated = loop {
        if let Some(w) = sys.writes(node) {
            if unknown == Unknown::Part(w.division, w.part) {
                break w.negated;
            }
            return None;
        }
        match &sys.term(node).kind {
            TermKind::Ref(NameRef::Var(v)) if unknown == Unknown::Var(*v) => break false,
            TermKind::Op(op, args) if invertible(*op) => {
                let arg = args.iter().position(|a| sys.occurrences(*a, unknown) > 0)?;
                let step = Descent { term: node, arg };
                let constant_zero = |consts: &mut Evaluator<'_>, t: TermId| {
                    sys.term(t).bt == BindingTime::Constant
                        && consts.term(t).value.is_some_and(|q| q.is_zero())
                };
                if nonzero_operands(sys, step)
                    .into_iter()
                    .any(|o| constant_zero(&mut consts, o))
                {
                    return None;
                }
                if in_divisor(sys, step) && target_const.as_ref().is_some_and(Rat::is_zero) {
                    return None;
                }
                let others: Option<Vec<Rat>> = args
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i != arg)
                    .map(|(_, a)| {
                        (sys.term(*a).bt == BindingTime::Constant)
                            .then(|| consts.term(*a).value)
                            .flatten()
                    })
                    .collect();
                target_const = match (target_const, others) {
                    (Some(t), Some(xs)) => step_value(*op, arg, &t, &xs),
                    _ => None,
                };
                steps.push(step);
                node = sys.through_syms(args[arg]);
            }
            _ => return None,
        }
    };
    Some(Inversion {
        equation,
        unknown,
        target,
        steps,
        negated,
    })
}

impl Inversion {
    /// The inversion's determinacy conditions: `rat_ne_0` on each other factor
    /// and each numerator on the way down whose binding time is parameter, in
    /// the order of the steps. A constant one holds, or the equation would not
    /// define the unknown; a call-time one is checked at invoke.
    ///
    /// ```
    /// use dimsolve::{
    ///     invert::try_define,
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     system::{
    ///         Unknown,
    ///         VarId,
    ///     },
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {params: {k: {domain: int}, m: {domain: int}}, for_some: {q: {domain: rat}},
    ///                 accepts: {a: [[$mul, 2, [$ratio, k, q], m]]}}
    /// instances: {}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let inv = try_define(&sys, sys.equations()[0], Unknown::Var(VarId(0)), |_| true).unwrap();
    /// let at: Vec<String> = inv.conditions(&sys).iter().map(|r| r.at.to_string()).collect();
    /// // m, the other parameter factor, then k, the numerator above q.
    /// assert_eq!(at, ["accepts.a[0].$mul[2]", "accepts.a[0].$mul[1].$ratio[0]"]);
    /// ```
    pub fn conditions(
        &self,
        sys: &System,
    ) -> Vec<Requirement> {
        self.steps
            .iter()
            .filter(|s| {
                matches!(sys.term(s.term).kind, TermKind::Op(Op::Mul, _)) || in_divisor(sys, **s)
            })
            .flat_map(|s| nonzero_operands(sys, *s))
            .filter(|o| sys.term(*o).bt == BindingTime::Parameter)
            .map(|o| Requirement {
                at: sys.term(o).at.clone(),
                operand: Operand::Term(o),
                membership: Membership::rat_ne_0(),
                guards: vec![],
                bt: BindingTime::Parameter,
            })
            .collect()
    }

    /// The unknowns the inversion reads, besides its own: every other unknown
    /// of its equation.
    ///
    /// ```
    /// use dimsolve::{
    ///     invert::try_define,
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     system::{
    ///         Unknown,
    ///         VarId,
    ///     },
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {for_some: {d: {domain: int}, s: {domain: rat}}, accepts: {a: [d, [$mul, s, d]]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let inv = try_define(&sys, sys.equations()[1], Unknown::Var(VarId(1)), |_| true).unwrap();
    /// assert_eq!(inv.reads(&sys), [Unknown::Var(VarId(0))]);
    /// // d, bound at the call, is checked there: no determinacy condition.
    /// assert!(inv.conditions(&sys).is_empty());
    /// ```
    pub fn reads(
        &self,
        sys: &System,
    ) -> Vec<Unknown> {
        sys.equation_unknowns(self.equation)
            .into_iter()
            .filter(|v| *v != self.unknown)
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        read::read_case,
        resolve::resolve_case,
        system::{
            Part,
            VarId,
        },
    };

    fn system(text: &str) -> System {
        resolve_case(&read_case(text).unwrap()).unwrap().system
    }

    proptest::proptest! {
        /// Inversion through a fold agrees with forward evaluation: from the
        /// value a `$add` or a `$mul` takes forward, with the unknown's value in its
        /// argument `arg`, a step gives that value back, and the partial
        /// results it goes through are the fold's own: those between the top
        /// and the unknown, from the top down, and those to its left.
        #[test]
        fn inversion_through_a_fold_agrees_with_forward_evaluation(
            args in proptest::collection::vec((-40i64..40, 1i64..4), 2..6),
            pick in 0usize..6,
            product in proptest::bool::ANY,
        ) {
            let op = if product { Op::Mul } else { Op::Add };
            let xs: Vec<Rat> = args
                .iter()
                .map(|(n, d)| Rat::from(*n).checked_div(&Rat::from(*d)).unwrap())
                .collect();
            let arg = pick % xs.len();
            // Nonzero factors: the step requires them.
            if product && xs.iter().enumerate().any(|(i, x)| i != arg && x.is_zero()) {
                return Ok(());
            }
            let apply = |a: &Rat, b: &Rat| if product { a.clone() * b.clone() } else { a.clone() + b.clone() };
            let mut partials = vec![xs[0].clone()];
            for x in &xs[1..] {
                let next = apply(partials.last().unwrap(), x);
                partials.push(next);
            }
            let target = partials.last().unwrap().clone();
            let others: Vec<Rat> = xs
                .iter()
                .enumerate()
                .filter(|(i, _)| *i != arg)
                .map(|(_, x)| x.clone())
                .collect();
            let n = xs.len();
            proptest::prop_assert_eq!(step_value(op, arg, &target, &others), Some(xs[arg].clone()));
            let (down, left) = step_partials(op, arg, &target, &others).unwrap();
            let expected_down: Vec<Rat> = (arg.max(1)..n - 1).rev().map(|j| partials[j].clone()).collect();
            let expected_left: Vec<Rat> = (1..arg).map(|j| partials[j].clone()).collect();
            proptest::prop_assert_eq!(down, expected_down);
            proptest::prop_assert_eq!(left, expected_left);
        }
    }

    /// Whether the first equation defines the first variable, with every
    /// other variable bound; and its conditions' paths.
    fn defines(text: &str) -> Option<Vec<String>> {
        let sys = system(text);
        let eq = sys.equations()[0];
        try_define(&sys, eq, Unknown::Var(VarId(0)), |_| true).map(|inv| {
            inv.conditions(&sys)
                .iter()
                .map(|r| r.at.to_string())
                .collect()
        })
    }

    fn contract(
        params: &str,
        dim: &str,
    ) -> String {
        format!(
            "contract: {{params: {{{params}}}, for_some: {{u: {{domain: rat}}, w: {{domain: rat}}}}, accepts: {{a: [{dim}]}}}}\ninstances: {{}}"
        )
    }

    #[test]
    fn sums_differences_and_negations_always_invert() {
        for dim in [
            "[$add, u, 1, w]",
            "[$sub, u, w]",
            "[$sub, w, u]",
            "[$neg, u]",
            "[$add, [$neg, [$sub, 3, u]], w]",
        ] {
            assert_eq!(defines(&contract("", dim)), Some(vec![]), "{dim}");
        }
    }

    #[test]
    fn a_product_inverts_when_every_other_factor_is_nonzero() {
        // A constant factor: decided at determine.
        assert_eq!(defines(&contract("", "[$mul, 2, u]")), Some(vec![]));
        assert_eq!(defines(&contract("", "[$mul, 0, u]")), None);
        assert_eq!(defines(&contract("", "[$mul, [$sub, 2, 2], u]")), None);
        // A parameter factor: a determinacy condition at its operand.
        assert_eq!(
            defines(&contract("k: {domain: int}", "[$mul, u, k, 3]")),
            Some(vec!["accepts.a[0].$mul[1]".to_string()])
        );
        // A call-time factor: checked at invoke, no condition.
        assert_eq!(defines(&contract("", "[$mul, u, w]")), Some(vec![]));
    }

    #[test]
    fn a_quotient_inverts_for_its_numerator_and_its_divisor() {
        // The divisor is the operator's own requirement: never a condition.
        assert_eq!(
            defines(&contract("k: {domain: int}", "[$ratio, u, k]")),
            Some(vec![])
        );
        // With the unknown in the divisor, the numerator is a requirement.
        assert_eq!(
            defines(&contract("k: {domain: int}", "[$ratio, k, u]")),
            Some(vec!["accepts.a[0].$ratio[0]".to_string()])
        );
        assert_eq!(defines(&contract("", "[$ratio, 0, u]")), None);
        assert_eq!(defines(&contract("", "[$ratio, w, u]")), Some(vec![]));
    }

    #[test]
    fn a_constant_quotient_of_zero_never_defines_its_divisor() {
        let rule = |rhs: &str| {
            format!(
                "contract: {{for_some: {{u: {{domain: rat}}}}, rules: {{r: [$eq, [$ratio, 6, u], {rhs}]}}, yields: {{y: [1]}}}}"
            )
        };
        assert_eq!(defines(&rule("3")), Some(vec![]));
        assert_eq!(defines(&rule("0")), None);
        assert_eq!(defines(&rule("[$sub, 2, 2]")), None);
        // [$add, [$ratio, 6, u], 1] = 1: the quotient must be 0.
        let text = "contract: {for_some: {u: {domain: rat}}, rules: {r: [$eq, 1, [$add, [$ratio, 6, u], 1]]}, yields: {y: [1]}}";
        assert_eq!(defines(text), None);
    }

    #[test]
    fn operators_above_l0_and_repeats_are_not_inverted() {
        for dim in [
            "[$max, u, 2]",
            "[$div, u, 2]",
            "[$pow, u, 2]",
            "[$add, u, u]",
            "[$mul, u, [$if, [$gt, w, 1], u, 1]]",
        ] {
            assert_eq!(defines(&contract("", dim)), None, "{dim}");
        }
        // A sym counts each time it is named.
        let text = "contract: {for_some: {u: {domain: rat}}, let: {s: [$mul, 2, u]}, accepts: {a: [[$add, s, s]]}}";
        assert_eq!(defines(text), None);
    }

    #[test]
    fn the_way_down_goes_through_syms() {
        let text = "contract: {params: {k: {domain: int}}, for_some: {u: {domain: rat}}, let: {s: [$mul, u, k]}, accepts: {a: [[$add, s, 1]]}}\ninstances: {}";
        assert_eq!(defines(text), Some(vec!["let.s.$mul[1]".to_string()]));
    }

    #[test]
    fn every_other_variable_must_be_bound() {
        let sys = system(&contract("", "[$add, u, w]"));
        let eq = sys.equations()[0];
        let (u, w) = (Unknown::Var(VarId(0)), Unknown::Var(VarId(1)));
        assert!(try_define(&sys, eq, u, |v| v == w).is_some());
        assert!(try_define(&sys, eq, u, |_| false).is_none());
    }

    #[test]
    fn a_term_of_an_opened_division_gives_its_part() {
        let sys = system(
            "contract: {for_some: {h: {domain: int}, w: {domain: int}},
             accepts: {a: [[$add, [$mod, h, 4], w], [$mul, 2, [$div, h, 4]], [$add, h, [$div, h, 4]]]}}",
        );
        let eqs = sys.equations();
        let (h, w) = (Unknown::Var(VarId(0)), Unknown::Var(VarId(1)));
        let k = Unknown::Part(DivId(0), Part::Quotient);
        let m = Unknown::Part(DivId(0), Part::Remainder);
        // The remainder, with w bound; never h, which the term doesn't read.
        let inv = try_define(&sys, eqs[0], m, |u| u == w).unwrap();
        assert!(inv.steps.len() == 1 && !inv.negated);
        assert!(try_define(&sys, eqs[0], h, |_| true).is_none());
        assert!(try_define(&sys, eqs[1], k, |_| true).is_some());
        assert!(try_define(&sys, eqs[1], m, |_| true).is_none());
        // h occurs once: the term of the division reads its quotient.
        assert!(try_define(&sys, eqs[2], h, |u| u == k).is_some());
        assert!(try_define(&sys, eqs[2], h, |_| false).is_none());
    }

    #[test]
    fn a_defining_equation_defines_a_variable_of_its_dividend() {
        let sys = system(
            "contract: {params: {s: {domain: int}}, for_some: {h: {domain: int}},
             accepts: {a: [[$div, [$mul, h, s], 4]]}}\ninstances: {}",
        );
        let eq = Equation::Defining(DivId(0));
        let h = Unknown::Var(VarId(0));
        let k = Unknown::Part(DivId(0), Part::Quotient);
        let inv = try_define(&sys, eq, h, |_| true).unwrap();
        assert_eq!(inv.target, Target::Division(DivId(0)));
        let at: Vec<String> = inv
            .conditions(&sys)
            .iter()
            .map(|r| r.at.to_string())
            .collect();
        assert_eq!(at, ["accepts.a[0].$div[0].$mul[1]"]);
        // Its quotient and remainder must be bound; and it never defines them.
        assert!(try_define(&sys, eq, h, |u| u != k).is_none());
        assert!(try_define(&sys, eq, k, |_| true).is_none());
    }
}
