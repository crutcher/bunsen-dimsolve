//! Forward evaluation, with taint.
//!
//! An [`Evaluator`] computes the value of each term of a [`System`] from the
//! values it reads, as forward evaluation does (`spec/levels.md`, One meaning):
//! `$if` evaluates only the branch its condition takes, and an operator whose
//! operand is outside the membership the operator puts on it has no value. Each
//! value is a [`Val`]: a value, or none, and whether it is **tainted**, which
//! is whether it reads a failure (`spec/stages.md`, invoke). Each failed check
//! is kept as a [`Failure`], marked reported when every value it reads is
//! clean: on the boundary.
//!
//! Every value a node takes is bounded (`spec/stages.md`, Values past the
//! bound). Each term's value, and each variable's, goes through one check,
//! [`Rat::is_bounded`] on the result: a value past the bound is a `bound`
//! failure at the node, and the node has no value. A sym's value is its
//! definition's, so it is checked at the definition's term, never at the sym.
//!
//! A variable takes its value from its definition ([`Def`]): a given dim,
//! the other side of an equality rule, at L1 an inversion
//! ([`Evaluator::invert`]), which checks the inversion's requirements on
//! call-time values on its way down, or at L2 a block
//! ([`Evaluator::solve_block`]), solved by exact elimination.
//!
//! Resolve evaluates constant terms with it, instantiate parameter-time terms,
//! and invoke everything, with the values of the accepted dims and the
//! variables' definitions as its [`CallInputs`]. A strategy's plan may also
//! give it blocks factored at instantiate
//! ([`Evaluator::with_factored`]), and may have it stop at the first failed
//! check, with no report ([`Evaluator::stopping_at_first_failure`]).

use std::{
    collections::{
        BTreeMap,
        BTreeSet,
    },
    sync::Arc,
};

use crate::{
    affine::{
        Block,
        Product,
    },
    expr::Op,
    invert::{
        self,
        Descent,
        Inversion,
        Target,
    },
    membership::Membership,
    path::Path,
    poly,
    rational::{
        PastBound,
        Rat,
        bounded_fold,
    },
    strategy::Factorization,
    system::{
        BindingTime,
        DimRef,
        DivId,
        Equation,
        Guard,
        GuardSide,
        NameRef,
        Operand,
        ParamId,
        Part,
        Relation,
        RuleId,
        SealSource,
        SymId,
        System,
        TermId,
        TermKind,
        Unknown,
        VarId,
    },
};

/// A quotient on an inversion's way down whose divisor holds the unknown
/// ([`Evaluator::quotient_targets`]): the value it must take, which must be
/// nonzero unless its numerator is 0 (`spec/levels.md`, L1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuotientTarget {
    /// The quotient's term.
    pub term: TermId,
    /// The value the quotient must take.
    pub quotient: Val,
    /// The numerator's value.
    pub numerator: Val,
}

/// A computed value: a value or none, and whether it reads a failure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Val {
    /// The value; `None` when an operator on the way has none.
    pub value: Option<Rat>,
    /// Whether it reads a failed check. A value of `None` is always tainted.
    pub tainted: bool,
}

impl Val {
    /// A clean value.
    pub fn clean(value: Rat) -> Val {
        Val {
            value: Some(value),
            tainted: false,
        }
    }

    /// No value.
    pub fn none() -> Val {
        Val {
            value: None,
            tainted: true,
        }
    }
}

/// The kind of check a failure is of (`spec/format.md`, An invocation's
/// outcome).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Check {
    /// A value outside a membership.
    Membership,
    /// Two values of one node disagree.
    Equality,
    /// A rule or a guard is false.
    Rule,
    /// A value past the bound.
    Bound,
    /// A block is singular at the call, or more than one case holds, or one
    /// holds and another is undecided (L4).
    Determinacy,
    /// No case holds, and no failure is shared by every case taken (L4).
    Cases,
    /// A power must take a value that no value of its operand gives it (L5).
    Inverse,
}

impl Check {
    /// The check's name, as a result writes it.
    pub fn name(self) -> &'static str {
        match self {
            Check::Membership => "membership",
            Check::Equality => "equality",
            Check::Rule => "rule",
            Check::Bound => "bound",
            Check::Determinacy => "determinacy",
            Check::Cases => "cases",
            Check::Inverse => "inverse",
        }
    }
}

/// A failed check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Failure {
    /// The kind of check.
    pub check: Check,
    /// The path of the constraint that failed.
    pub at: Path,
    /// The value that failed it, where the check has one.
    pub value: Option<Rat>,
    /// Whether every value it reads is clean: it is on the boundary, and
    /// reported.
    pub reported: bool,
}

/// One side of an equality rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Side {
    /// The left side.
    Lhs,
    /// The right side.
    Rhs,
}

/// What computing a node gives, before its bound is checked: a value, or a
/// value known to be past the bound without computing it, and whether what it
/// reads is tainted.
enum Computed {
    /// A value, or none.
    Val(Val),
    /// Past the bound.
    PastBound {
        /// Whether it reads a tainted value.
        tainted: bool,
    },
}

/// How an unknown is defined, in the reference determination: which equation
/// binds it, or that it is bound with its division's dividend.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Def {
    /// A direct read: an accepted dim that is the variable alone.
    Dim(DimRef),
    /// An equality rule with the variable alone on one side: the variable is
    /// the other side's value.
    Rule {
        /// The rule.
        rule: RuleId,
        /// The side the variable is alone on.
        alone: Side,
    },
    /// A defining equation whose dividend is the variable alone: the variable
    /// is the divisor times the quotient, plus the remainder, at L3.
    Dividend(DivId),
    /// An equation that defines the unknown by inversion, from L1.
    Inverse(Inversion),
    /// A block of equations that binds the unknown with its other unknowns,
    /// from L2.
    Block(Arc<Block>),
    /// A quotient or a remainder bound with its division's dividend: computed
    /// forward, as the division's terms are, at every level.
    WithDividend(DivId),
    /// A quotient or a remainder from its division's defining equation, given
    /// the dividend and the other part: `k = (e − m)/c`, or `m = e − c·k`, at
    /// L3.
    Defining(DivId, Part),
    /// An internal variable the rounds leave unbound (`spec/levels.md`,
    /// `latent`), or a quotient or a remainder of a division over one: only
    /// its existence is asserted, and it has no value. What reads it does so
    /// through a sealed node, which takes its value from the equation that
    /// seals it.
    Latent,
}

impl Def {
    /// The equation the definition is from: a block's first, in path order.
    /// `None` for a quotient or a remainder bound with its dividend, which no
    /// equation binds, and for an unknown left unbound.
    pub fn equation(&self) -> Option<Equation> {
        match self {
            Def::Dim(d) => Some(Equation::Dim(*d)),
            Def::Rule { rule, .. } => Some(Equation::Rule(*rule)),
            Def::Inverse(inv) => Some(inv.equation),
            Def::Block(b) => Some(b.equations[0]),
            Def::Dividend(d) | Def::Defining(d, _) => Some(Equation::Defining(*d)),
            Def::WithDividend(_) | Def::Latent => None,
        }
    }

    /// The unknowns the definition reads, besides the one it defines.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::{
    ///         Determination,
    ///         determine,
    ///         implemented_profile,
    ///     },
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     system::{
    ///         Unknown,
    ///         VarId,
    ///     },
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {for_some: {b: {domain: int}, n: {domain: int}}, rules: {r: [$eq, n, [$add, b, 1]]}, accepts: {x: [b]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let Determination::Solvable(r) = determine(&sys, &implemented_profile()) else { panic!() };
    /// let r = r.unsplit().expect("the determination splits nothing");
    /// assert!(r.defs.vars[0].reads(&sys).is_empty());
    /// assert_eq!(r.defs.vars[1].reads(&sys), [Unknown::Var(VarId(0))]);
    /// assert_eq!(sys.equation_at(r.defs.vars[1].equation().unwrap()).to_string(), "rules.r");
    /// ```
    pub fn reads(
        &self,
        sys: &System,
    ) -> Vec<Unknown> {
        match self {
            Def::Dim(_) | Def::Latent => vec![],
            Def::Rule { rule, alone } => {
                let r = &sys.rules[rule.0].relation;
                sys.unknowns_read(match alone {
                    Side::Lhs => r.rhs,
                    Side::Rhs => r.lhs,
                })
            }
            Def::Dividend(d) => vec![
                Unknown::Part(*d, Part::Quotient),
                Unknown::Part(*d, Part::Remainder),
            ],
            Def::Inverse(inv) => inv.reads(sys),
            Def::Block(b) => b.reads(sys),
            Def::WithDividend(d) => sys.unknowns_read(sys.divisions[d.0].dividend),
            Def::Defining(d, part) => {
                let other = match part {
                    Part::Quotient => Part::Remainder,
                    Part::Remainder => Part::Quotient,
                };
                let mut out = sys.unknowns_read(sys.divisions[d.0].dividend);
                out.push(Unknown::Part(*d, other));
                out.sort();
                out
            }
        }
    }
}

/// Each unknown's definition, in the reference determination.
#[derive(Clone, Debug, PartialEq)]
pub struct Defs {
    /// Each variable's, by variable.
    pub vars: Vec<Def>,
    /// Each opened division's quotient's and remainder's, in that order, by
    /// division. Below L3 every one is [`Def::WithDividend`].
    pub parts: Vec<[Def; 2]>,
}

impl Defs {
    /// An unknown's definition.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::{
    ///         Determination,
    ///         determine,
    ///         implemented_profile,
    ///     },
    ///     eval::Def,
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     system::{
    ///         DivId,
    ///         Part,
    ///         Unknown,
    ///     },
    /// };
    ///
    /// let case = read_case("contract: {for_some: {h: {domain: int}}, accepts: {x: [h, [$div, h, 4]]}}").unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let Determination::Solvable(r) = determine(&sys, &implemented_profile()) else { panic!() };
    /// let r = r.unsplit().expect("the determination splits nothing");
    /// assert_eq!(r.defs.get(Unknown::Part(DivId(0), Part::Quotient)), &Def::WithDividend(DivId(0)));
    /// ```
    pub fn get(
        &self,
        u: Unknown,
    ) -> &Def {
        match u {
            Unknown::Var(v) => &self.vars[v.0],
            Unknown::Part(d, Part::Quotient) => &self.parts[d.0][0],
            Unknown::Part(d, Part::Remainder) => &self.parts[d.0][1],
        }
    }
}

/// What a call gives an evaluator: the given dims, and each unknown's
/// definition.
#[derive(Clone, Copy, Debug)]
pub struct CallInputs<'a> {
    /// The given values of each accepted shape, by shape.
    pub givens: &'a [Vec<Rat>],
    /// Each unknown's definition.
    pub defs: &'a Defs,
}

/// Evaluates terms forward, memoized, with taint.
///
/// ```
/// use caliper_contracts::{
///     eval::Evaluator,
///     read::read_case,
///     resolve::resolve_case,
/// };
///
/// let case = read_case(
///     "contract: {for_some: {}, let: {s: [$ratio, 6, 4]}, yields: {y: [[$add, s, 3/2]]}}",
/// )
/// .unwrap();
/// let resolved = resolve_case(&case).unwrap();
/// let sys = &resolved.system;
/// let mut ev = Evaluator::constant(sys);
/// let v = ev.term(sys.yields[0].dims[0].term);
/// assert_eq!(v.value.unwrap().to_string(), "3");
/// ```
pub struct Evaluator<'a> {
    sys: &'a System,
    params: Option<&'a [Rat]>,
    call: Option<CallInputs<'a>>,
    witness: Option<&'a [Rat]>,
    terms: Vec<Option<Val>>,
    past: Vec<bool>,
    syms: Vec<Option<Val>>,
    vars: Vec<Option<Val>>,
    parts: Vec<[Option<Val>; 2]>,
    givens: Vec<Vec<Option<Val>>>,
    blocks: BTreeMap<Equation, Vec<Val>>,
    /// The blocks whose equations' terms have taken their values forward, by
    /// first equation.
    forwarded: BTreeSet<Equation>,
    failures: Vec<Failure>,
    /// The failures that are undecided, by index in `failures`.
    undecided: BTreeSet<usize>,
    /// The blocks factored ahead of the call, by first equation.
    factored: Option<&'a BTreeMap<Equation, Factorization>>,
    /// Whether to stop at the first failed check, keeping no failures.
    stopping: bool,
    /// Whether a check has failed, when stopping.
    stopped: bool,
}

impl<'a> Evaluator<'a> {
    fn new(
        sys: &'a System,
        params: Option<&'a [Rat]>,
        call: Option<CallInputs<'a>>,
    ) -> Evaluator<'a> {
        Evaluator {
            sys,
            params,
            call,
            witness: None,
            terms: vec![None; sys.terms.len()],
            past: vec![false; sys.terms.len()],
            syms: vec![None; sys.syms.len()],
            vars: vec![None; sys.vars.len()],
            parts: vec![[None, None]; sys.divisions.len()],
            givens: sys
                .accepts
                .iter()
                .map(|s| vec![None; s.dims.len()])
                .collect(),
            blocks: BTreeMap::new(),
            forwarded: BTreeSet::new(),
            failures: Vec::new(),
            undecided: BTreeSet::new(),
            factored: None,
            stopping: false,
            stopped: false,
        }
    }

    /// An evaluator of constants: parameters and variables have no value.
    pub fn constant(sys: &'a System) -> Evaluator<'a> {
        Evaluator::new(sys, None, None)
    }

    /// An evaluator under parameter values, by parameter: variables have no
    /// value.
    pub fn with_params(
        sys: &'a System,
        params: &'a [Rat],
    ) -> Evaluator<'a> {
        Evaluator::new(sys, Some(params), None)
    }

    /// An evaluator of a call: parameter values, the given dims and the
    /// variables' definitions.
    pub fn with_call(
        sys: &'a System,
        params: &'a [Rat],
        call: CallInputs<'a>,
    ) -> Evaluator<'a> {
        Evaluator::new(sys, Some(params), Some(call))
    }

    /// An evaluator of a witness: parameter values, and each variable's value
    /// given, by variable. Forward evaluation of a solve's witness gives back
    /// its shapes.
    pub fn with_witness(
        sys: &'a System,
        params: &'a [Rat],
        witness: &'a [Rat],
    ) -> Evaluator<'a> {
        let mut ev = Evaluator::new(sys, Some(params), None);
        ev.witness = Some(witness);
        ev
    }

    /// The same evaluator, with blocks factored ahead of the call, by first
    /// equation (`crate::strategy`, `factored`). Such a block's coefficients
    /// and divisors read only constants and parameters, which instantiate has
    /// checked: solving it evaluates only what its equations read at the
    /// call, its rests and given dims, and substitutes their values into its
    /// factorization. Its values and failures are elimination's.
    pub fn with_factored(
        mut self,
        factored: &'a BTreeMap<Equation, Factorization>,
    ) -> Evaluator<'a> {
        self.factored = Some(factored);
        self
    }

    /// The same evaluator, stopping at the first failed check
    /// (`crate::strategy`, `fast-reject`): it keeps no failure, and works out
    /// no boundary. Once a check fails, [`failed`](Evaluator::failed) is
    /// true, and every value asked for after it has none.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     eval::Evaluator,
    ///     read::read_case,
    ///     resolve::resolve_case,
    /// };
    ///
    /// let case = read_case("contract: {params: {t: {domain: rat}}, for_some: {}, yields: {y: [[$ratio, 1, t], t]}}
    /// instances: {}")
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let params = [0.into()];
    /// let mut ev = Evaluator::with_params(&sys, &params).stopping_at_first_failure();
    /// assert_eq!(ev.term(sys.yields[0].dims[0].term).value, None);
    /// assert!(ev.failed());
    /// assert!(ev.failures().is_empty());
    /// assert_eq!(ev.term(sys.yields[0].dims[1].term).value, None);
    /// ```
    pub fn stopping_at_first_failure(mut self) -> Evaluator<'a> {
        self.stopping = true;
        self
    }

    /// Whether a check has failed so far.
    pub fn failed(&self) -> bool {
        self.stopped || !self.failures.is_empty()
    }

    /// The failures found so far, in the order found.
    pub fn failures(&self) -> &[Failure] {
        &self.failures
    }

    /// Whether a failure on the boundary refutes its case (`spec/levels.md`,
    /// L4, At a call): a reported failure that is not undecided. A failure is
    /// undecided when it says only that the way can't be followed: a
    /// `membership` failure of a requirement an inversion adds that is not
    /// its operator's own (the other factor of a `$mul`, the numerator of a
    /// `$ratio` whose divisor holds the unknown, and the zero quotient at
    /// the same step, a power's exponent or base), or a singular block's
    /// `determinacy`. Every other failure refutes.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::{
    ///         Determination,
    ///         implemented_profile,
    ///         determine,
    ///     },
    ///     eval::{
    ///         CallInputs,
    ///         Evaluator,
    ///         Def,
    ///     },
    ///     rational::Rat,
    ///     read::read_case,
    ///     resolve::resolve_case,
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {for_some: {w: {domain: int}, h: {domain: int}}, accepts: {a: [[$add, w, 1], [$mul, h, w]]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let Determination::Solvable(r) = determine(&sys, &implemented_profile()) else {
    ///     panic!()
    /// };
    /// let r = r.unsplit().expect("the determination splits nothing");
    /// let Def::Inverse(inv) = &r.defs.vars[1] else { panic!() };
    /// // w = 0: the factor w can't be divided out, which says nothing of h.
    /// let givens = [vec![Rat::from(1), Rat::from(5)]];
    /// let mut ev = Evaluator::with_call(&sys, &[], CallInputs { givens: &givens, defs: &r.defs });
    /// assert_eq!(ev.invert(inv).value, None);
    /// assert!(ev.failed() && !ev.refutes());
    /// ```
    pub fn refutes(&self) -> bool {
        self.failures
            .iter()
            .enumerate()
            .any(|(i, f)| f.reported && !self.undecided.contains(&i))
    }

    /// Records a failed check.
    pub fn fail(
        &mut self,
        check: Check,
        at: Path,
        value: Option<Rat>,
        reported: bool,
    ) {
        if self.stopping {
            self.stopped = true;
            return;
        }
        self.failures.push(Failure {
            check,
            at,
            value,
            reported,
        });
    }

    /// Records a failed check that is undecided ([`refutes`](Evaluator::refutes)).
    fn fail_undecided(
        &mut self,
        check: Check,
        at: Path,
        value: Option<Rat>,
        reported: bool,
    ) {
        if !self.stopping {
            self.undecided.insert(self.failures.len());
        }
        self.fail(check, at, value, reported);
    }

    /// A value checked against a membership: a failure at `at` taints it.
    pub fn check_membership(
        &mut self,
        val: Val,
        membership: &Membership,
        at: &Path,
    ) -> Val {
        match &val.value {
            Some(q) if !membership.contains(q) => {
                self.fail(Check::Membership, at.clone(), Some(q.clone()), !val.tainted);
                Val {
                    value: val.value,
                    tainted: true,
                }
            }
            _ => val,
        }
    }

    /// A term's value. A value past the bound is a `bound` failure at the
    /// term, which then has no value; a reference to a name takes the name's
    /// value, already checked.
    pub fn term(
        &mut self,
        id: TermId,
    ) -> Val {
        if self.stopped {
            return Val::none();
        }
        if let Some(v) = &self.terms[id.0] {
            return v.clone();
        }
        if let Some(seal) = self.sys.seal(id) {
            let v = self.sealed(seal);
            self.terms[id.0] = Some(v.clone());
            return v;
        }
        let computed = self.compute(id);
        let v = match self.sys.term(id).kind {
            TermKind::Ref(_) => match computed {
                Computed::Val(v) => v,
                Computed::PastBound { .. } => Val::none(),
            },
            _ => {
                let at = self.sys.term(id).at.clone();
                let (v, past) = self.bounded(computed, &at);
                self.past[id.0] = past;
                v
            }
        };
        self.terms[id.0] = Some(v.clone());
        v
    }

    /// A sealed node's value (`spec/levels.md`, `latent`): the other side's,
    /// of the equation that seals it, already checked against the bound. At
    /// a call, its existence condition, when it is a call requirement, is
    /// checked on it: a failure is `membership` at the node's path, and
    /// taints it.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::{
    ///         Determination,
    ///         determine,
    ///         implemented_profile,
    ///     },
    ///     eval::{
    ///         CallInputs,
    ///         Evaluator,
    ///     },
    ///     rational::Rat,
    ///     read::read_case,
    ///     resolve::resolve_case,
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {for_some: {b: {domain: int}, gh: {domain: int_ge_1, witness: internal},
    ///                             gw: {domain: int_ge_1, witness: internal}},
    ///                 let: {tokens: [$mul, gh, gw]}, rules: {fit: [$eq, tokens, [$sub, b, 3]]},
    ///                 accepts: {t: [b]}, yields: {y: [[$add, tokens, 1]]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let Determination::Solvable(s) = determine(&sys, &implemented_profile()) else {
    ///     panic!()
    /// };
    /// let case = &s.cases[0];
    /// let given = |t: i64| [vec![Rat::from(t)]];
    /// let y = case.system.yields[0].dims[0].term;
    /// let defs = &case.reference.defs;
    /// let nine = given(9);
    /// let mut ev = Evaluator::with_call(&case.system, &[], CallInputs { givens: &nine, defs });
    /// assert_eq!(ev.term(y).value, Some(Rat::from(7)));
    /// // 0 is the product of no gh, gw ≥ 1: the failure is at tokens, and
    /// // taints what reads it.
    /// let three = given(3);
    /// let mut ev = Evaluator::with_call(&case.system, &[], CallInputs { givens: &three, defs });
    /// assert!(ev.term(y).tainted);
    /// let at: Vec<String> = ev.failures().iter().map(|f| f.at.to_string()).collect();
    /// assert_eq!(at, ["let.tokens"]);
    /// ```
    fn sealed(
        &mut self,
        seal: &'a crate::system::Seal,
    ) -> Val {
        let v = match seal.source {
            SealSource::Dim(d) => self.given(d),
            SealSource::Term(t) => self.term(t),
            SealSource::Defining(d) => self.division_target(d),
        };
        match &seal.existence {
            Some(r) if r.bt == BindingTime::Call && self.call.is_some() => {
                self.check_membership(v, &r.membership, &r.at)
            }
            _ => v,
        }
    }

    /// Whether a term is itself past the bound: its own value is, though what
    /// it reads is not. The term is evaluated.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     eval::Evaluator,
    ///     read::read_case,
    ///     resolve::resolve_case,
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {params: {t: {domain: int}}, for_some: {}, yields: {y: [[$add, [$pow, 9, [$pow, 9, t]], 1]]}}
    /// instances: {i: {t: 9}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let params = [9.into()];
    /// let mut ev = Evaluator::with_params(&sys, &params);
    /// let y = sys.yields[0].dims[0].term;
    /// assert!(!ev.is_past_bound(y));
    /// assert_eq!(ev.term(y).value, None);
    /// let power = sys.terms.iter().position(|t| t.at.to_string() == "yields.y[0].$add[0]").unwrap();
    /// assert!(ev.is_past_bound(caliper_contracts::system::TermId(power)));
    /// ```
    pub fn is_past_bound(
        &mut self,
        id: TermId,
    ) -> bool {
        self.term(id);
        self.past[id.0]
    }

    /// The bound check, the one every node's value goes through: a value past
    /// the bound is a `bound` failure at `at`, reported when what it reads is
    /// clean, and leaves no value. Also whether it was past the bound.
    fn bounded(
        &mut self,
        computed: Computed,
        at: &Path,
    ) -> (Val, bool) {
        let tainted = match computed {
            Computed::Val(v) => match &v.value {
                Some(q) if !q.is_bounded() => v.tainted,
                _ => return (v, false),
            },
            Computed::PastBound { tainted } => tainted,
        };
        self.fail(Check::Bound, at.clone(), None, !tainted);
        (Val::none(), true)
    }

    /// A sym's value, checked against its declared membership.
    pub fn sym(
        &mut self,
        s: SymId,
    ) -> Val {
        if let Some(v) = &self.syms[s.0] {
            return v.clone();
        }
        let sym = &self.sys.syms[s.0];
        let v = self.term(sym.def);
        let v = match &sym.membership {
            Some(m) => self.check_membership(v, m, &sym.at),
            None => v,
        };
        self.syms[s.0] = Some(v.clone());
        v
    }

    /// A parameter's value.
    pub fn param(
        &self,
        p: ParamId,
    ) -> Val {
        match self.params {
            Some(values) => Val::clean(values[p.0].clone()),
            None => Val::none(),
        }
    }

    /// A given dim's value, checked against the implicit membership of dims.
    pub fn given(
        &mut self,
        dim: DimRef,
    ) -> Val {
        if self.stopped {
            return Val::none();
        }
        if let Some(v) = &self.givens[dim.shape.0][dim.index] {
            return v.clone();
        }
        let v = match self.call {
            Some(call) => {
                let at = self.sys.accepts[dim.shape.0].dims[dim.index].at.clone();
                let v = Val::clean(call.givens[dim.shape.0][dim.index].clone());
                self.check_membership(v, &Membership::int_ge_1(), &at)
            }
            None => Val::none(),
        };
        self.givens[dim.shape.0][dim.index] = Some(v.clone());
        v
    }

    /// A variable's value, from its definition, checked against its membership.
    pub fn var(
        &mut self,
        v: VarId,
    ) -> Val {
        if self.stopped {
            return Val::none();
        }
        if let Some(val) = &self.vars[v.0] {
            return val.clone();
        }
        if let Some(w) = self.witness {
            return Val::clean(w[v.0].clone());
        }
        let Some(call) = self.call else {
            return Val::none();
        };
        let def = &call.defs.vars[v.0];
        if *def == Def::Latent {
            self.vars[v.0] = Some(Val::none());
            return Val::none();
        }
        let val = match def {
            Def::Dim(dim) => self.given(*dim),
            Def::Rule { rule, alone } => {
                let r = &self.sys.rules[rule.0].relation;
                let other = match alone {
                    Side::Lhs => r.rhs,
                    Side::Rhs => r.lhs,
                };
                self.term(other)
            }
            Def::Dividend(d) => self.division_target(*d),
            _ => self.defined(Unknown::Var(v), def),
        };
        let var = &self.sys.vars[v.0];
        let (val, _) = self.bounded(Computed::Val(val), &var.at);
        let val = self.check_membership(val, &var.membership, &var.at);
        self.vars[v.0] = Some(val.clone());
        if let Def::Block(b) = def {
            self.forward(b);
        }
        val
    }

    /// The value an inversion or a block gives an unknown, before its own
    /// checks.
    fn defined(
        &mut self,
        u: Unknown,
        def: &Def,
    ) -> Val {
        match def {
            Def::Inverse(inv) => self.invert(inv),
            Def::Block(b) => {
                let at = b
                    .unknowns
                    .iter()
                    .position(|x| *x == u)
                    .expect("a block binds its unknowns");
                self.solve_block(b).swap_remove(at)
            }
            _ => unreachable!("only an inversion or a block defines any unknown"),
        }
    }

    /// An unknown's value: a variable's, or a quotient's or a remainder's.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::{Determination, determine},
    ///     eval::{CallInputs, Evaluator},
    ///     profile::{Level, Profile},
    ///     rational::Rat,
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     system::{DivId, Part, Unknown, VarId},
    /// };
    ///
    /// let case = read_case("contract: {for_some: {h: {domain: int}}, accepts: {a: [[$div, h, 4], [$mod, h, 4]]}}").unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let Determination::Solvable(r) = determine(&sys, &Profile::of_level(Level::L3)) else { panic!() };
    /// let r = r.unsplit().expect("the determination splits nothing");
    /// let givens = [vec![Rat::from(3), Rat::from(1)]];
    /// let mut ev = Evaluator::with_call(&sys, &[], CallInputs { givens: &givens, defs: &r.defs });
    /// assert_eq!(ev.unknown(Unknown::Part(DivId(0), Part::Quotient)).value, Some(Rat::from(3)));
    /// // h by the defining equation: 4·3 + 1.
    /// assert_eq!(ev.unknown(Unknown::Var(VarId(0))).value, Some(Rat::from(13)));
    /// ```
    pub fn unknown(
        &mut self,
        u: Unknown,
    ) -> Val {
        match u {
            Unknown::Var(v) => self.var(v),
            Unknown::Part(d, part) => self.part(d, part),
        }
    }

    /// A quotient's or a remainder's value (`spec/levels.md`, L3).
    ///
    /// Bound with its dividend, or with no definition (outside a call), it is
    /// computed forward from the dividend and the divisor, as the division's
    /// terms are, and checked nowhere: the terms carry their own checks.
    /// Otherwise it is bound by an equation or a block, and checked when it
    /// is bound: past the bound, it is a `bound` failure at its division's
    /// path, and has no value; then the quotient must be an integer, and the
    /// remainder lie in `[0, c)`. A failure is `membership`, at the first term
    /// that writes the part, with that term's value (a `$ceil` gives the
    /// quotient negated), or, when none writes it, at the division's first
    /// term, with the part's value. A failure taints it.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::{
    ///         Determination,
    ///         determine,
    ///     },
    ///     eval::{
    ///         CallInputs,
    ///         Evaluator,
    ///     },
    ///     profile::{
    ///         Level,
    ///         Profile,
    ///     },
    ///     rational::Rat,
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     system::{
    ///         DivId,
    ///         Part,
    ///         VarId,
    ///     },
    /// };
    ///
    /// let case = read_case("contract: {for_some: {h: {domain: int}}, accepts: {a: [[$div, h, 4], [$mod, h, 4]]}}").unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let Determination::Solvable(r) = determine(&sys, &Profile::of_level(Level::L3)) else { panic!() };
    /// let r = r.unsplit().expect("the determination splits nothing");
    /// let givens = [vec![Rat::from(3), Rat::from(5)]];
    /// let mut ev = Evaluator::with_call(&sys, &[], CallInputs { givens: &givens, defs: &r.defs });
    /// // The remainder, 5, is out of [0, 4): it fails at the mod term, and h reads it.
    /// assert!(ev.part(DivId(0), Part::Remainder).tainted);
    /// assert_eq!(ev.failures()[0].at.to_string(), "accepts.a[1]");
    /// assert!(ev.var(VarId(0)).tainted);
    /// ```
    pub fn part(
        &mut self,
        d: DivId,
        part: Part,
    ) -> Val {
        if self.stopped {
            return Val::none();
        }
        let slot = usize::from(part == Part::Remainder);
        if let Some(val) = &self.parts[d.0][slot] {
            return val.clone();
        }
        let def = match (self.witness, self.call) {
            (None, Some(call)) => call.defs.get(Unknown::Part(d, part)),
            _ => &Def::WithDividend(d),
        };
        let val = match def {
            Def::WithDividend(_) => {
                let val = self.forward_part(d, part);
                self.parts[d.0][slot] = Some(val.clone());
                return val;
            }
            Def::Latent => {
                self.parts[d.0][slot] = Some(Val::none());
                return Val::none();
            }
            Def::Defining(_, _) => self.by_defining(d, part),
            _ => self.defined(Unknown::Part(d, part), def),
        };
        let division = &self.sys.divisions[d.0];
        let (val, _) = self.bounded(Computed::Val(val), &division.at);
        let val = self.check_range(d, part, val);
        self.parts[d.0][slot] = Some(val.clone());
        if let Def::Block(b) = def {
            self.forward(b);
        }
        val
    }

    /// A part's range check, when it is bound by an equation or a block.
    fn check_range(
        &mut self,
        d: DivId,
        part: Part,
        val: Val,
    ) -> Val {
        let sys = self.sys;
        let division = &sys.divisions[d.0];
        let Some(x) = val.value.clone() else {
            return val;
        };
        let holds = match part {
            Part::Quotient => x.is_integer(),
            Part::Remainder => {
                let c = match division.divisor {
                    Some(c) => self.term(c).value,
                    None => Some(Rat::one()),
                };
                match c {
                    Some(c) => !x.is_negative() && x < c,
                    None => true,
                }
            }
        };
        if holds {
            return val;
        }
        let writer = division.terms.iter().find_map(|t| {
            sys.writes(*t)
                .filter(|w| w.part == part)
                .map(|w| (*t, w.negated))
        });
        let (at, value) = match writer {
            Some((t, negated)) => (
                sys.term(t).at.clone(),
                if negated { -x.clone() } else { x.clone() },
            ),
            None => (division.at.clone(), x.clone()),
        };
        self.fail(Check::Membership, at, Some(value), !val.tainted);
        Val {
            value: Some(x),
            tainted: true,
        }
    }

    /// A division's dividend's value: its first term's first argument, negated
    /// when that term is a `$ceil`.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     eval::Evaluator,
    ///     rational::Rat,
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     system::{DivId, Part},
    /// };
    ///
    /// let case = read_case("contract: {for_some: {h: {domain: int}}, accepts: {a: [[$ceil, [$ratio, h, 2]]]}}").unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let witness = [Rat::from(7)];
    /// let mut ev = Evaluator::with_witness(&sys, &[], &witness);
    /// // [$ceil, [$ratio, 7, 2]] is 4: the negation of [$floor, [$neg, 7/2]], whose dividend is −7/2.
    /// assert_eq!(ev.dividend(DivId(0)).value, Some(Rat::from(-7).checked_div(&Rat::from(2)).unwrap()));
    /// assert_eq!(ev.part(DivId(0), Part::Quotient).value, Some(Rat::from(-4)));
    /// assert_eq!(ev.term(sys.accepts[0].dims[0].term).value, Some(Rat::from(4)));
    /// ```
    pub fn dividend(
        &mut self,
        d: DivId,
    ) -> Val {
        let division = &self.sys.divisions[d.0];
        let v = self.term(division.dividend);
        if division.negated {
            Val {
                value: v.value.map(|x| -x),
                tainted: v.tainted,
            }
        } else {
            v
        }
    }

    /// A division's divisor's value: 1 for `$floor` and `$ceil`.
    fn divisor(
        &mut self,
        d: DivId,
    ) -> Val {
        match self.sys.divisions[d.0].divisor {
            Some(c) => self.term(c),
            None => Val::clean(Rat::one()),
        }
    }

    /// A part computed forward from the dividend and the divisor: none when
    /// the divisor is not positive, whose requirement each term checks. A
    /// part past the bound is a `bound` failure at its division's path.
    fn forward_part(
        &mut self,
        d: DivId,
        part: Part,
    ) -> Val {
        let e = self.dividend(d);
        let c = self.divisor(d);
        let tainted = e.tainted || c.tainted;
        let value = match (e.value, c.value) {
            (Some(e), Some(c)) if !c.is_negative() && !c.is_zero() => match part {
                Part::Quotient => e.div_floor(&c),
                Part::Remainder => e.mod_floor(&c),
            },
            _ => None,
        };
        match value {
            Some(v) => {
                let at = self.sys.divisions[d.0].at.clone();
                self.bounded(
                    Computed::Val(Val {
                        value: Some(v),
                        tainted,
                    }),
                    &at,
                )
                .0
            }
            None => Val::none(),
        }
    }

    /// A value of a division's defining equation, `c·k` or `c·k + m`, from
    /// the values it reads: a value of its own, bounded, at the division's
    /// path (`spec/stages.md`, Values past the bound).
    fn division_value(
        &mut self,
        d: DivId,
        value: Option<Rat>,
        tainted: bool,
    ) -> Val {
        let Some(value) = value else {
            return Val::none();
        };
        let at = self.sys.divisions[d.0].at.clone();
        self.bounded(
            Computed::Val(Val {
                value: Some(value),
                tainted,
            }),
            &at,
        )
        .0
    }

    /// A division's `c·k`, from its divisor and its quotient.
    fn c_k(
        &mut self,
        d: DivId,
        c: &Val,
        k: &Val,
    ) -> Val {
        let value = match (&c.value, &k.value) {
            (Some(c), Some(k)) => Some(c.clone() * k.clone()),
            _ => None,
        };
        self.division_value(d, value, c.tainted || k.tainted)
    }

    /// A division's `c·k + m`, from its `c·k` and its remainder.
    fn c_k_m(
        &mut self,
        d: DivId,
        ck: &Val,
        m: &Val,
    ) -> Val {
        let value = match (&ck.value, &m.value) {
            (Some(ck), Some(m)) => Some(ck.clone() + m.clone()),
            _ => None,
        };
        self.division_value(d, value, ck.tainted || m.tainted)
    }

    /// A part from its division's defining equation, given the dividend and
    /// the other part: `k = (e − m)/c`, with `c·k = e − m` a value on the way
    /// down; or `m = e − c·k`, with `c·k` taken forward.
    fn by_defining(
        &mut self,
        d: DivId,
        part: Part,
    ) -> Val {
        let e = self.dividend(d);
        let c = self.divisor(d);
        match part {
            Part::Quotient => {
                let m = self.part(d, Part::Remainder);
                let value = match (&e.value, &m.value) {
                    (Some(e), Some(m)) => Some(e.clone() - m.clone()),
                    _ => None,
                };
                let ck = self.division_value(d, value, e.tainted || m.tainted);
                let tainted = ck.tainted || c.tainted;
                match (ck.value, c.value) {
                    (Some(ck), Some(c)) => match ck.checked_div(&c) {
                        Some(k) => Val {
                            value: Some(k),
                            tainted,
                        },
                        None => Val::none(),
                    },
                    _ => Val::none(),
                }
            }
            Part::Remainder => {
                let k = self.part(d, Part::Quotient);
                let ck = self.c_k(d, &c, &k);
                let tainted = e.tainted || ck.tainted;
                match (e.value, ck.value) {
                    (Some(e), Some(ck)) => Val {
                        value: Some(e - ck),
                        tainted,
                    },
                    _ => Val::none(),
                }
            }
        }
    }

    /// The value of a division's `c·k + m`, negated when its first term is a
    /// `$ceil`: what its defining equation gives the dividend's written
    /// argument. `c·k` and `c·k + m` are each bounded, at the division's path.
    fn division_target(
        &mut self,
        d: DivId,
    ) -> Val {
        let (_, ckm) = self.defining_values(d);
        if self.sys.divisions[d.0].negated {
            Val {
                value: ckm.value.map(|x| -x),
                tainted: ckm.tainted,
            }
        } else {
            ckm
        }
    }

    /// A defining equation, checked where it defines nothing: its dividend
    /// must be its divisor times its quotient, plus its remainder. A failure
    /// is `equality` at its path, with the dividend's value, reported when
    /// every value it reads is clean.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::{Determination, determine},
    ///     eval::{CallInputs, Check, Evaluator},
    ///     profile::{Level, Profile},
    ///     rational::Rat,
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     system::DivId,
    /// };
    ///
    /// // The quotient and the remainder are bound by a[0] and a[1], then h by
    /// // the rule, from the quotient: the defining equation, 2h = 4k + m,
    /// // defines nothing, and is a check.
    /// let case = read_case(
    ///     "contract: {for_some: {h: {domain: int}}, rules: {r: [$eq, h, [$add, [$div, [$mul, 2, h], 4], 1]]},
    ///                 accepts: {a: [[$div, [$mul, 2, h], 4], [$mod, [$mul, 2, h], 4]]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let Determination::Solvable(r) = determine(&sys, &Profile::of_level(Level::L3)) else { panic!() };
    /// let r = r.unsplit().expect("the determination splits nothing");
    /// // k = 3 and m = 1, so h = 4, and 2h = 8 is not 4·3 + 1.
    /// let givens = [vec![Rat::from(3), Rat::from(1)]];
    /// let mut ev = Evaluator::with_call(&sys, &[], CallInputs { givens: &givens, defs: &r.defs });
    /// ev.check_defining(DivId(0));
    /// assert_eq!(ev.failures().len(), 1);
    /// assert_eq!(ev.failures()[0].check, Check::Equality);
    /// assert_eq!(ev.failures()[0].at.to_string(), "accepts.a[0].$div[0]");
    /// assert_eq!(ev.failures()[0].value, Some(Rat::from(8)));
    /// ```
    pub fn check_defining(
        &mut self,
        d: DivId,
    ) {
        let e = self.dividend(d);
        let (_, ckm) = self.defining_values(d);
        let clean = !(e.tainted || ckm.tainted);
        if let (Some(e), Some(ckm)) = (e.value, ckm.value)
            && e != ckm
        {
            let at = self.sys.divisions[d.0].defining_at.clone();
            self.fail(Check::Equality, at, Some(e), clean);
        }
    }

    /// Once a block is solved, the terms of its equations take their values
    /// forward, and meet the bound (`spec/stages.md`, Values past the bound):
    /// each of its variables first, then each equation's terms, in path
    /// order. Once for each block.
    fn forward(
        &mut self,
        block: &Block,
    ) {
        if !self.forwarded.insert(block.equations[0]) {
            return;
        }
        if self.solve_block(block).iter().any(|v| v.value.is_none()) {
            return;
        }
        for u in &block.unknowns {
            self.unknown(*u);
        }
        for eq in &block.equations {
            for t in self.sys.equation_terms(*eq) {
                self.term(t);
            }
            if let Equation::Defining(d) = eq {
                let _ = self.defining_values(*d);
            }
        }
    }

    /// A division's `c·k` and `c·k + m`, from its divisor and its parts, each
    /// bounded at the division's path.
    fn defining_values(
        &mut self,
        d: DivId,
    ) -> (Val, Val) {
        let c = self.divisor(d);
        let k = self.part(d, Part::Quotient);
        let m = self.part(d, Part::Remainder);
        let ck = self.c_k(d, &c, &k);
        let ckm = self.c_k_m(d, &ck, &m);
        (ck, ckm)
    }

    /// The value an inversion's target takes: the given dim's, or the rule's
    /// other side's.
    fn target(
        &mut self,
        target: Target,
    ) -> Val {
        match target {
            Target::Given(d) => self.given(d),
            Target::Term(t) => self.term(t),
            Target::Division(d) => self.division_target(d),
        }
    }

    /// The other arguments of an inversion's step, each with its value.
    fn others(
        &mut self,
        step: Descent,
    ) -> (Op, Vec<(TermId, Val)>) {
        let TermKind::Op(op, args) = &self.sys.term(step.term).kind else {
            unreachable!("an inversion steps through operators")
        };
        let others = args
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != step.arg)
            .map(|(_, a)| (*a, self.term(*a)))
            .collect();
        (*op, others)
    }

    /// The value an inversion gives its unknown (`spec/levels.md`, L1), before
    /// the unknown's own bound and membership are checked.
    ///
    /// It goes down from the equation's side, each step from the value its
    /// term must take to the value of the argument that holds the unknown. At
    /// each step it checks the step's requirements on call-time values: each
    /// other factor of `$mul`, the divisor or the numerator of `$ratio`, and,
    /// with the unknown in a divisor, the value the quotient must take, each
    /// nonzero. A zero is a `membership` failure at the operand, or at the
    /// quotient's term, with the value 0. Through a `$pow` (L5), the other
    /// operand meets the step's requirement
    /// ([`invert::power_requirement`]), or fails as `membership` at it, with
    /// its value; then a value with no root or log is an `inverse` failure at
    /// the power, with the value the power must take. Each failure of a
    /// requirement the inversion adds, not its operator's own, is undecided
    /// ([`refutes`](Evaluator::refutes)): a zero factor of a `$mul`, a zero
    /// numerator over a divisor that holds the unknown, with the zero
    /// quotient at the same step, and a power's operand outside its step's
    /// requirement. The way stops at the
    /// first step where some fail, and the unknown is tainted. Each term on the
    /// way down takes the value the step gives it, which must be bounded: one
    /// past the bound is a `bound` failure at the term. A step through a `$add`
    /// or a `$mul` of more than two arguments goes through its partial results
    /// ([`invert::step_partials`]): those between the top and the unknown,
    /// and those to its left, taken forward; one past the bound is a `bound`
    /// failure at the step's term, and the unknown has no value. The unknown
    /// reads the target and every other operand on the way down, each
    /// evaluated whether or not the way reaches its step; a step with an
    /// operand that has no value checks no requirement, and gives none.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::{
    ///         Determination,
    ///         implemented_profile,
    ///         determine,
    ///     },
    ///     eval::{
    ///         CallInputs,
    ///         Evaluator,
    ///         Def,
    ///     },
    ///     rational::Rat,
    ///     read::read_case,
    ///     resolve::resolve_case,
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {for_some: {d: {domain: int}, s: {domain: rat}}, accepts: {a: [d, [$mul, s, d]]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let Determination::Solvable(r) = determine(&sys, &implemented_profile()) else {
    ///     panic!()
    /// };
    /// let r = r.unsplit().expect("the determination splits nothing");
    /// let Def::Inverse(inv) = &r.defs.vars[1] else { panic!() };
    /// let givens = [vec![Rat::from(2), Rat::from(5)]];
    /// let mut ev = Evaluator::with_call(&sys, &[], CallInputs { givens: &givens, defs: &r.defs });
    /// assert_eq!(ev.invert(inv).value, Some("5/2".parse().unwrap()));
    /// ```
    pub fn invert(
        &mut self,
        inv: &Inversion,
    ) -> Val {
        let sys = self.sys;
        let mut target = self.target(inv.target);
        // The unknown reads every other operand on the way down, whether or
        // not the way reaches its step.
        let steps: Vec<(Op, Vec<(TermId, Val)>)> =
            inv.steps.iter().map(|step| self.others(*step)).collect();
        for (step, (op, others)) in inv.steps.iter().zip(steps) {
            // A step with an operand that has no value has none to give, and
            // checks no requirement: what left the operand none is reported.
            if others.iter().any(|(_, v)| v.value.is_none()) {
                return Val::none();
            }
            let tainted = target.tainted || others.iter().any(|(_, v)| v.tainted);
            let zero = |v: &Val| v.value.as_ref().is_some_and(Rat::is_zero);
            let mut failed = false;
            if matches!(op, Op::Mul | Op::Ratio) {
                for (o, v) in &others {
                    if zero(v) {
                        let at = sys.term(*o).at.clone();
                        // A `$ratio`'s divisor is its own requirement; the
                        // other factor of a `$mul`, or the numerator over a
                        // divisor that holds the unknown, is the inversion's.
                        let own = op == Op::Ratio && step.arg == 0;
                        if own {
                            self.fail(Check::Membership, at, Some(Rat::zero()), !v.tainted);
                        } else {
                            self.fail_undecided(
                                Check::Membership,
                                at,
                                Some(Rat::zero()),
                                !v.tainted,
                            );
                        }
                        failed = true;
                    }
                }
            }
            if invert::in_divisor(sys, *step) && zero(&target) {
                let at = sys.term(step.term).at.clone();
                // A zero quotient refutes where the numerator is nonzero, and
                // with a zero numerator, 0/h = 0 holds for every h.
                if failed {
                    self.fail_undecided(Check::Membership, at, Some(Rat::zero()), !target.tainted);
                } else {
                    self.fail(Check::Membership, at, Some(Rat::zero()), !target.tainted);
                }
                failed = true;
            }
            if let Some(need) = invert::power_requirement(sys, *step) {
                let (o, v) = &others[0];
                if let Some(q) = &v.value
                    && !need.contains(q)
                {
                    let at = sys.term(*o).at.clone();
                    self.fail_undecided(Check::Membership, at, Some(q.clone()), !v.tainted);
                    failed = true;
                }
            }
            if failed {
                return Val::none();
            }
            let Some(xs) = others
                .iter()
                .map(|(_, v)| v.value.clone())
                .collect::<Option<Vec<Rat>>>()
            else {
                return Val::none();
            };
            let Some(t) = target.value.as_ref() else {
                return Val::none();
            };
            // The partial results between the top and the unknown, and those
            // to its left, are values of the step's node, bounded.
            let Some((down, left)) = invert::step_partials(op, step.arg, t, &xs) else {
                return Val::none();
            };
            if down.iter().chain(&left).any(|p| !p.is_bounded()) {
                let at = sys.term(step.term).at.clone();
                self.fail(Check::Bound, at, None, !tainted);
                return Val::none();
            }
            let Some(value) = invert::descend(sys, *step, t, &xs) else {
                // A power must take a value with no root or log.
                if op == Op::Pow {
                    let at = sys.term(step.term).at.clone();
                    self.fail(Check::Inverse, at, Some(t.clone()), !tainted);
                }
                return Val::none();
            };
            let TermKind::Op(_, args) = &sys.term(step.term).kind else {
                unreachable!("an inversion steps through operators")
            };
            let next = sys.through_syms(args[step.arg]);
            if !matches!(sys.term(next).kind, TermKind::Ref(NameRef::Var(_))) && !value.is_bounded()
            {
                let at = sys.term(next).at.clone();
                self.fail(Check::Bound, at, None, !tainted);
                return Val::none();
            }
            target = Val {
                value: Some(value),
                tainted,
            };
        }
        if inv.negated {
            target.value = target.value.map(|x| -x);
        }
        target
    }

    /// The values a block gives its unknowns, in the order of its unknowns,
    /// before each unknown's own bound and membership are checked
    /// (`spec/levels.md`, L2, Solving a block).
    ///
    /// It evaluates every value its equations read: each divisor of a `$ratio`
    /// over an unknown, whose requirement it checks itself, since forward
    /// evaluation never applies that division (a divisor of 0 is a
    /// `membership` failure at the divisor, with the value 0); each
    /// coefficient and each rest; and each given dim. Each unknown reads all
    /// of them, so it is tainted when any is, and has no value when any has
    /// none. Then it eliminates, exactly: a singular block is a `determinacy`
    /// failure at its first equation in path order, with no value, and its
    /// unknowns have none. A solve is done once, for all its unknowns.
    ///
    /// A block factored ahead of the call
    /// ([`with_factored`](Evaluator::with_factored)) evaluates no divisor and
    /// no coefficient, since they read only constants and parameters, and
    /// substitutes the values of the rest into its factorization instead of
    /// eliminating: the same values, the same taint and the same failures.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::{
    ///         Determination,
    ///         determine,
    ///         implemented_profile,
    ///     },
    ///     eval::{
    ///         CallInputs,
    ///         Evaluator,
    ///         Def,
    ///     },
    ///     rational::Rat,
    ///     read::read_case,
    ///     resolve::resolve_case,
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, [$mul, 2, w]], [$sub, h, w]]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let Determination::Solvable(r) = determine(&sys, &implemented_profile()) else {
    ///     panic!()
    /// };
    /// let r = r.unsplit().expect("the determination splits nothing");
    /// let Def::Block(b) = &r.defs.vars[0] else { panic!() };
    /// let givens = [vec![Rat::from(6), Rat::from(3)]];
    /// let mut ev = Evaluator::with_call(&sys, &[], CallInputs { givens: &givens, defs: &r.defs });
    /// let values: Vec<Option<Rat>> = ev.solve_block(b).into_iter().map(|v| v.value).collect();
    /// assert_eq!(values, [Some(Rat::from(4)), Some(Rat::from(1))]);
    /// ```
    pub fn solve_block(
        &mut self,
        block: &Block,
    ) -> Vec<Val> {
        if let Some(vals) = self.blocks.get(&block.equations[0]) {
            return vals.clone();
        }
        let vals = self.compute_block(block);
        self.blocks.insert(block.equations[0], vals.clone());
        vals
    }

    fn compute_block(
        &mut self,
        block: &Block,
    ) -> Vec<Val> {
        let sys = self.sys;
        let mut tainted = false;
        let mut defined = true;
        // Every value its equations read, whatever its coefficient.
        for v in block.reads(sys) {
            let val = self.unknown(v);
            tainted |= val.tainted;
            defined &= val.value.is_some();
        }
        // A factored block's divisors and coefficients read only constants
        // and parameters, checked at instantiate: they are clean, and have
        // values.
        let factored = self.factored.and_then(|f| f.get(&block.equations[0]));
        let matrix = match factored {
            Some(_) => None,
            None => {
                let (matrix, divisors_tainted) = self.eliminated_coefficients(block, &mut defined);
                tainted |= divisors_tainted;
                Some(matrix)
            }
        };
        // A defining equation's `c·k` and `c·k + m` are values: where its
        // quotient and remainder are bound before the block, they are taken
        // before it is solved, and past the bound, the block has no values.
        for eq in &block.equations {
            if let Equation::Defining(d) = eq
                && !block
                    .unknowns
                    .iter()
                    .any(|u| matches!(u, Unknown::Part(e, _) if e == d))
            {
                let (ck, ckm) = self.defining_values(*d);
                defined &= ck.value.is_some() && ckm.value.is_some();
            }
        }
        let mut rhs = Vec::new();
        for f in &block.forms {
            let rest = self.sum(&f.rest);
            tainted |= rest.tainted;
            let given = match f.given {
                Some(d) => self.given(d),
                None => Val::clean(Rat::zero()),
            };
            tainted |= given.tainted;
            rhs.push(match (given.value, rest.value) {
                (Some(g), Some(r)) => Some(g - r),
                _ => None,
            });
        }
        let none = vec![Val::none(); block.unknowns.len()];
        let (Some(rhs), true) = (rhs.into_iter().collect::<Option<Vec<Rat>>>(), defined) else {
            return none;
        };
        let solved = match (factored, matrix) {
            (Some(f), _) => Some(f.solve(&rhs)),
            (None, Some(Some(matrix))) => poly::solve(matrix, rhs),
            (None, _) => return none,
        };
        match solved {
            Some(xs) => xs
                .into_iter()
                .map(|x| Val {
                    value: Some(x),
                    tainted,
                })
                .collect(),
            None => {
                let at = sys.equation_at(block.equations[0]).clone();
                self.fail_undecided(Check::Determinacy, at, None, !tainted);
                none
            }
        }
    }

    /// The coefficients of a block solved by elimination at the call: each
    /// divisor of a `$ratio` over an unknown, in path order, whose requirement
    /// it checks itself (a divisor of 0 leaves `defined` false), then the
    /// coefficient matrix, as [`block_coefficients`](Evaluator::block_coefficients).
    /// Also whether any of them is tainted.
    fn eliminated_coefficients(
        &mut self,
        block: &Block,
        defined: &mut bool,
    ) -> (Option<Vec<Vec<Rat>>>, bool) {
        let sys = self.sys;
        let mut tainted = false;
        let mut divisors: Vec<TermId> = block
            .forms
            .iter()
            .flat_map(|f| f.divisors.iter().copied())
            .collect();
        divisors.sort_by(|a, b| sys.term(*a).at.cmp(&sys.term(*b).at));
        divisors.dedup();
        for d in divisors {
            let v = self.term(d);
            tainted |= v.tainted;
            match &v.value {
                None => *defined = false,
                Some(q) if q.is_zero() => {
                    let at = sys.term(d).at.clone();
                    self.fail(Check::Membership, at, Some(Rat::zero()), !v.tainted);
                    *defined = false;
                }
                Some(_) => {}
            }
        }
        let (matrix, read_tainted) = self.block_coefficients(block);
        (matrix, tainted || read_tainted)
    }

    /// A block's coefficients' values, a row for each equation and a column
    /// for each unknown, or none when one has none; and whether any is
    /// tainted.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::{
    ///         Determination,
    ///         determine,
    ///         implemented_profile,
    ///     },
    ///     eval::Evaluator,
    ///     rational::Rat,
    ///     read::read_case,
    ///     resolve::resolve_case,
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}},
    ///                 accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w]]}}\ninstances: {}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let Determination::Solvable(r) = determine(&sys, &implemented_profile()) else {
    ///     panic!()
    /// };
    /// let r = r.unsplit().expect("the determination splits nothing");
    /// let params = [Rat::from(-1)];
    /// let mut ev = Evaluator::with_params(&sys, &params);
    /// let (m, _) = ev.block_coefficients(&r.blocks[0]);
    /// let r = |n: i64| Rat::from(n);
    /// assert_eq!(m, Some(vec![vec![r(1), r(-1)], vec![r(1), r(-1)]]));
    /// ```
    pub fn block_coefficients(
        &mut self,
        block: &Block,
    ) -> (Option<Vec<Vec<Rat>>>, bool) {
        let mut tainted = false;
        let mut rows = Vec::new();
        for f in &block.forms {
            let mut row = Vec::new();
            for v in &block.unknowns {
                let c = self.sum(f.coefficient(*v));
                tainted |= c.tainted;
                row.push(c.value);
            }
            rows.push(row.into_iter().collect::<Option<Vec<Rat>>>());
        }
        let matrix: Option<Vec<Vec<Rat>>> = rows.into_iter().collect();
        let tainted = tainted || matrix.is_none();
        (matrix, tainted)
    }

    /// The value of a sum of products: each product's scale, times its
    /// factors, over its divisors. Every term is evaluated, so its failures
    /// are found whatever else has no value.
    fn sum(
        &mut self,
        products: &[Product],
    ) -> Val {
        let mut tainted = false;
        let mut total = Some(Rat::zero());
        for p in products {
            let mut value = Some(p.scale.clone());
            for f in &p.factors {
                let v = self.term(*f);
                tainted |= v.tainted;
                value = value.zip(v.value).map(|(a, b)| a * b);
            }
            for (d, part) in &p.parts {
                let v = self.part(*d, *part);
                tainted |= v.tainted;
                value = value.zip(v.value).map(|(a, b)| a * b);
            }
            for d in &p.divisors {
                let v = self.term(*d);
                tainted |= v.tainted;
                value = value.zip(v.value).and_then(|(a, b)| a.checked_div(&b));
            }
            total = total.zip(value).map(|(a, b)| a + b);
        }
        Val {
            tainted: tainted || total.is_none(),
            value: total,
        }
    }

    /// The value each quotient on an inversion's way down must take, where the
    /// unknown is in its divisor, with its numerator's value
    /// ([`QuotientTarget`]): each value none where the evaluator doesn't know
    /// it. Under parameter values alone, a value here is known at instantiate.
    /// No requirement is checked.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::{
    ///         Determination,
    ///         determine,
    ///         implemented_profile,
    ///     },
    ///     eval::{
    ///         Evaluator,
    ///         Def,
    ///     },
    ///     rational::Rat,
    ///     read::read_case,
    ///     resolve::resolve_case,
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {params: {k: {domain: rat}}, for_some: {q: {domain: rat}}, rules: {r: [$eq, [$add, [$ratio, 6, q], 1], k]}, yields: {y: [1]}}
    /// instances: {}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let Determination::Solvable(r) = determine(&sys, &implemented_profile()) else { panic!() };
    /// let r = r.unsplit().expect("the determination splits nothing");
    /// let Def::Inverse(inv) = &r.defs.vars[0] else { panic!() };
    /// let params = [Rat::from(1)];
    /// let mut ev = Evaluator::with_params(&sys, &params);
    /// let targets = ev.quotient_targets(inv);
    /// assert_eq!(sys.term(targets[0].term).at.to_string(), "rules.r.$eq[0].$add[0]");
    /// assert_eq!(targets[0].quotient.value, Some(Rat::zero()));
    /// assert_eq!(targets[0].numerator.value, Some(Rat::from(6)));
    /// ```
    pub fn quotient_targets(
        &mut self,
        inv: &Inversion,
    ) -> Vec<QuotientTarget> {
        let mut out = Vec::new();
        let mut target = self.target(inv.target);
        for step in &inv.steps {
            let (_, others) = self.others(*step);
            if invert::in_divisor(self.sys, *step) {
                out.push(QuotientTarget {
                    term: step.term,
                    quotient: target.clone(),
                    numerator: others[0].1.clone(),
                });
            }
            let tainted = target.tainted || others.iter().any(|(_, v)| v.tainted);
            let xs: Option<Vec<Rat>> = others.into_iter().map(|(_, v)| v.value).collect();
            let value = match (&target.value, xs) {
                (Some(t), Some(xs)) => invert::descend(self.sys, *step, t, &xs),
                _ => None,
            };
            target = match value {
                Some(v) => Val {
                    value: Some(v),
                    tainted,
                },
                None => Val::none(),
            };
        }
        out
    }

    /// A relation's truth: `None` when a side has no value; and whether it
    /// reads a tainted value.
    pub fn relation(
        &mut self,
        r: &Relation,
    ) -> (Option<bool>, bool) {
        let a = self.term(r.lhs);
        let b = self.term(r.rhs);
        let tainted = a.tainted || b.tainted;
        match (a.value, b.value) {
            (Some(a), Some(b)) => (Some(r.rel.holds(&a, &b)), tainted),
            _ => (None, true),
        }
    }

    /// A guard's truth, as [`relation`](Evaluator::relation).
    pub fn guard(
        &mut self,
        g: &Guard,
    ) -> (Option<bool>, bool) {
        let a = self.guard_side(&g.lhs);
        let b = self.guard_side(&g.rhs);
        let tainted = a.tainted || b.tainted;
        match (a.value, b.value) {
            (Some(a), Some(b)) => (Some(g.rel.holds(&a, &b)), tainted),
            _ => (None, true),
        }
    }

    fn guard_side(
        &mut self,
        s: &GuardSide,
    ) -> Val {
        match s {
            GuardSide::Term(t) => self.term(*t),
            GuardSide::Const(c) => Val::clean(c.clone()),
        }
    }

    /// A requirement's operand's value.
    pub fn operand(
        &mut self,
        o: Operand,
    ) -> Val {
        match o {
            Operand::Term(t) => self.term(t),
            Operand::Sym(s) => {
                let def = self.sys.syms[s.0].def;
                self.term(def)
            }
        }
    }

    fn compute(
        &mut self,
        id: TermId,
    ) -> Computed {
        let sys = self.sys;
        if let (Some(w), None, Some(call)) = (sys.writes(id), self.witness, self.call)
            && !matches!(
                call.defs.get(Unknown::Part(w.division, w.part)),
                Def::WithDividend(_)
            )
        {
            let v = self.part(w.division, w.part);
            return Computed::Val(Val {
                value: v.value.map(|x| if w.negated { -x } else { x }),
                tainted: v.tainted,
            });
        }
        match &sys.term(id).kind {
            TermKind::Num(n) => Computed::Val(Val::clean(n.clone())),
            TermKind::Ref(NameRef::Param(p)) => Computed::Val(self.param(*p)),
            TermKind::Ref(NameRef::Var(v)) => Computed::Val(self.var(*v)),
            TermKind::Ref(NameRef::Sym(s)) => Computed::Val(self.sym(*s)),
            TermKind::If(r, t, e) => {
                let (holds, tainted) = self.relation(r);
                let branch = match holds {
                    Some(true) => self.term(*t),
                    Some(false) => self.term(*e),
                    None => return Computed::Val(Val::none()),
                };
                Computed::Val(Val {
                    value: branch.value,
                    tainted: branch.tainted || tainted,
                })
            }
            TermKind::Op(op, args) => match sys.writes(id) {
                // A term of an opened division reads its quotient or its
                // remainder, not its dividend: both are bound with the
                // dividend, each meeting the bound at the division's path,
                // and its defining equation's `c·k` and `c·k + m` are values,
                // which neither part reads. The term checks its own divisor's
                // requirement.
                Some(w) => {
                    if matches!(op, Op::Quot | Op::Rem) {
                        let c = self.term(args[1]);
                        if !self.operand_ok(args[1], &c, &Membership::rat_gt_0()) {
                            return Computed::Val(Val::none());
                        }
                    }
                    let _ = self.defining_values(w.division);
                    let v = self.part(w.division, w.part);
                    Computed::Val(Val {
                        value: v.value.map(|x| if w.negated { -x } else { x }),
                        tainted: v.tainted,
                    })
                }
                None => self.apply(*op, args),
            },
        }
    }

    /// An operand checked against the membership its operator puts on it;
    /// `false` when it fails, or has no value.
    fn operand_ok(
        &mut self,
        id: TermId,
        val: &Val,
        membership: &Membership,
    ) -> bool {
        match &val.value {
            None => false,
            Some(q) if membership.contains(q) => true,
            Some(q) => {
                let at = self.sys.term(id).at.clone();
                self.fail(Check::Membership, at, Some(q.clone()), !val.tainted);
                false
            }
        }
    }

    fn apply(
        &mut self,
        op: Op,
        args: &[TermId],
    ) -> Computed {
        let vals: Vec<Val> = args.iter().map(|a| self.term(*a)).collect();
        let tainted = vals.iter().any(|v| v.tainted);
        // Each operand's requirement, checked when the operand has a value.
        let defined = match op {
            Op::Ratio => self.operand_ok(args[1], &vals[1], &Membership::rat_ne_0()),
            Op::Quot | Op::Rem => self.operand_ok(args[1], &vals[1], &Membership::rat_gt_0()),
            Op::Pow => {
                let exponent_ok = self.operand_ok(
                    args[1],
                    &vals[1],
                    &Membership::of(crate::membership::Domain::Int),
                );
                let negative = vals[1].value.as_ref().is_some_and(Rat::is_negative);
                // The base's requirement is guarded by `[$lt, k, 0]` alone, so
                // it applies whether or not the exponent is an integer.
                let base_ok =
                    !negative || self.operand_ok(args[0], &vals[0], &Membership::rat_ne_0());
                exponent_ok && base_ok
            }
            _ => true,
        };
        if !defined {
            return Computed::Val(Val::none());
        }
        let Some(xs) = vals
            .into_iter()
            .map(|v| v.value)
            .collect::<Option<Vec<Rat>>>()
        else {
            return Computed::Val(Val::none());
        };
        // A power is decided from sizes before it is computed: its operands
        // are bounded, but its value need not be.
        if op == Op::Pow {
            return match xs[0].bounded_pow(&xs[1]) {
                Some(Ok(v)) => Computed::Val(Val {
                    value: Some(v),
                    tainted,
                }),
                Some(Err(PastBound)) => Computed::PastBound { tainted },
                None => Computed::Val(Val::none()),
            };
        }
        // A `$add` or a `$mul` folds from the left, and each partial result is
        // a value of its node, bounded as its result is.
        let folded = match op {
            Op::Add => Some(bounded_fold(&xs, |a, b| a.clone() + b.clone())),
            Op::Mul => Some(bounded_fold(&xs, |a, b| a.clone() * b.clone())),
            _ => None,
        };
        match folded {
            Some(Ok(v)) => {
                return Computed::Val(Val {
                    value: Some(v),
                    tainted,
                });
            }
            Some(Err(PastBound)) => return Computed::PastBound { tainted },
            None => {}
        }
        let value = match op {
            Op::Add | Op::Mul => None,
            Op::Sub => Some(xs[0].clone() - xs[1].clone()),
            Op::Neg => Some(-xs[0].clone()),
            Op::Ratio => xs[0].checked_div(&xs[1]),
            Op::Quot => xs[0].div_floor(&xs[1]),
            Op::Rem => xs[0].mod_floor(&xs[1]),
            Op::Floor => xs[0].div_floor(&Rat::one()),
            Op::Ceil => (-xs[0].clone()).div_floor(&Rat::one()).map(|k| -k),
            Op::Min => xs.into_iter().min(),
            Op::Max => xs.into_iter().max(),
            Op::Abs => Some(if xs[0].is_negative() {
                -xs[0].clone()
            } else {
                xs[0].clone()
            }),
            Op::Pow | Op::If => None,
        };
        match value {
            Some(v) => Computed::Val(Val {
                value: Some(v),
                tainted,
            }),
            None => Computed::Val(Val::none()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        read::read_case,
        resolve::resolve_case,
    };

    fn system(text: &str) -> System {
        resolve_case(&read_case(text).unwrap()).unwrap().system
    }

    #[test]
    fn if_evaluates_only_the_branch_taken() {
        let sys = system(
            "contract: {params: {t: {domain: rat}}, for_some: {}, yields: {y: [[$if, [$gt, t, 0], [$ratio, 1, t], 1]]}}
instances: {i: {t: 0}}",
        );
        let params = [Rat::zero()];
        let mut ev = Evaluator::with_params(&sys, &params);
        let v = ev.term(sys.yields[0].dims[0].term);
        assert_eq!(v, Val::clean(Rat::one()));
        assert!(ev.failures().is_empty());
    }

    #[test]
    fn an_operand_outside_its_membership_leaves_its_operator_no_value() {
        let sys = system(
            "contract: {params: {t: {domain: rat}}, for_some: {}, yields: {y: [[$add, 1, [$ratio, 1, t]], [$mod, 3, t], [$pow, t, -1]]}}
instances: {i: {t: 0}}",
        );
        let params = [Rat::zero()];
        let mut ev = Evaluator::with_params(&sys, &params);
        for d in &sys.yields[0].dims {
            assert_eq!(ev.term(d.term), Val::none());
        }
        let at: Vec<String> = ev.failures().iter().map(|f| f.at.to_string()).collect();
        assert_eq!(
            at,
            [
                "yields.y[0].$add[1].$ratio[1]",
                "yields.y[1].$mod[1]",
                "yields.y[2].$pow[0]"
            ]
        );
        assert!(ev.failures().iter().all(|f| f.reported));
    }

    #[test]
    fn a_power_past_the_bound_is_decided_promptly() {
        // [$pow, 9, [$pow, 9, t]] at t = 9: 9^387420489, never computed.
        let sys = system(
            "contract: {params: {t: {domain: int}}, for_some: {}, yields: {y: [[$pow, 9, [$pow, 9, t]], [$add, [$pow, 9, [$pow, 9, t]], 1]]}}
instances: {i: {t: 9}}",
        );
        let params = [Rat::from(9)];
        let started = std::time::Instant::now();
        let mut ev = Evaluator::with_params(&sys, &params);
        for d in &sys.yields[0].dims {
            assert_eq!(ev.term(d.term), Val::none());
        }
        assert!(started.elapsed() < std::time::Duration::from_secs(5));
        let failed: Vec<(String, &str, bool)> = ev
            .failures()
            .iter()
            .map(|f| (f.at.to_string(), f.check.name(), f.reported))
            .collect();
        assert_eq!(
            failed,
            [
                ("yields.y[0]".to_string(), "bound", true),
                ("yields.y[1].$add[0]".to_string(), "bound", true),
            ]
        );
        assert!(ev.failures().iter().all(|f| f.value.is_none()));
    }

    #[test]
    fn a_value_past_the_bound_leaves_its_node_no_value() {
        // y[0]'s sum is past the bound. y[1]'s product is too, but it reads m,
        // tainted by m's membership, so it is not on the boundary. A sym is
        // checked at its definition, and a reference to it takes its value.
        let sys = system(
            "contract: {params: {t: {domain: int}}, for_some: {},
              let: {m: {be: [$mul, t, 1], domain: int, le: 10}, s: [$mul, t, t]},
              yields: {y: [[$add, t, t], [$mul, m, m], s, [$add, s, 1]]}}
instances: {i: {t: 1}}",
        );
        let params = [Rat::from(crate::rational::BOUND)];
        let mut ev = Evaluator::with_params(&sys, &params);
        let values: Vec<Option<Rat>> = sys.yields[0]
            .dims
            .iter()
            .map(|d| ev.term(d.term).value)
            .collect();
        assert_eq!(values, [None, None, None, None]);
        let failed: Vec<(String, &str, bool)> = ev
            .failures()
            .iter()
            .map(|f| (f.at.to_string(), f.check.name(), f.reported))
            .collect();
        assert_eq!(
            failed,
            [
                ("yields.y[0]".to_string(), "bound", true),
                ("let.m".to_string(), "membership", true),
                ("yields.y[1]".to_string(), "bound", false),
                ("let.s".to_string(), "bound", true),
            ]
        );
        let s_ref = sys.yields[0].dims[2].term;
        assert!(!ev.is_past_bound(s_ref));
        assert!(ev.is_past_bound(sys.syms[1].def));
    }

    #[test]
    fn taint_follows_what_a_value_reads() {
        let sys = system(
            "contract: {for_some: {b: {domain: int, ge: 2}}, let: {s: {be: [$add, b, 1], domain: int, ge: 9}}, accepts: {x: [b]}}",
        );
        let givens = [vec![Rat::one()]];
        let defs = Defs {
            vars: vec![Def::Dim(DimRef {
                shape: crate::system::ShapeId(0),
                index: 0,
            })],
            parts: vec![],
        };
        let mut ev = Evaluator::with_call(
            &sys,
            &[],
            CallInputs {
                givens: &givens,
                defs: &defs,
            },
        );
        let s = ev.sym(SymId(0));
        assert_eq!(s.value, Some(Rat::from(2)));
        assert!(s.tainted);
        let reported: Vec<(String, bool)> = ev
            .failures()
            .iter()
            .map(|f| (f.at.to_string(), f.reported))
            .collect();
        assert_eq!(
            reported,
            [
                ("for_some.b".to_string(), true),
                ("let.s".to_string(), false)
            ]
        );
    }

    /// The failures of a call at L3, as `check at value`.
    fn l3_failures(
        text: &str,
        givens: &[i64],
    ) -> Vec<String> {
        failures_at(crate::profile::Level::L3, text, givens)
    }

    /// The failures of a call at a level, as `check at value`.
    fn failures_at(
        level: crate::profile::Level,
        text: &str,
        givens: &[i64],
    ) -> Vec<String> {
        let sys = system(text);
        let crate::determine::Determination::Solvable(r) =
            crate::determine::determine(&sys, &crate::profile::Profile::of_level(level))
        else {
            panic!()
        };
        let r = r.unsplit().expect("the determination splits nothing");
        let givens = [givens.iter().map(|v| Rat::from(*v)).collect::<Vec<_>>()];
        let mut ev = Evaluator::with_call(
            &sys,
            &[],
            CallInputs {
                givens: &givens,
                defs: &r.defs,
            },
        );
        for k in 0..sys.vars.len() {
            let _ = ev.var(VarId(k));
        }
        for d in 0..sys.divisions.len() {
            let _ = ev.part(DivId(d), Part::Quotient);
            let _ = ev.part(DivId(d), Part::Remainder);
        }
        for d in &sys.accepts[0].dims {
            let _ = ev.term(d.term);
        }
        ev.failures()
            .iter()
            .map(|f| {
                let v = f
                    .value
                    .as_ref()
                    .map(|v| format!(" {v}"))
                    .unwrap_or_default();
                format!("{} {}{v}", f.check.name(), f.at)
            })
            .collect()
    }

    #[test]
    fn a_quotient_past_the_bound_fails_at_its_division() {
        // h is bound by a[0]; its quotient by 1/1000 is past the bound, at
        // the division's path, a[1], and the `$div` term has no value.
        assert_eq!(
            l3_failures(
                "contract: {for_some: {h: {domain: int}}, accepts: {a: [h, [$mod, h, 1/1000], [$div, h, 1/1000]]}}",
                &[10_000_000_000_000, 1, 1],
            ),
            ["bound accepts.a[1]"]
        );
    }

    #[test]
    fn a_defining_equation_s_values_meet_the_bound_at_the_division() {
        // 3·k + m = 2⁵³: past the bound at the division's path, and c, which
        // the defining equation would give, has no value.
        let text =
            "contract: {for_some: {c: {domain: int}}, accepts: {a: [[$div, c, 3], [$mod, c, 3]]}}";
        assert_eq!(
            l3_failures(text, &[3_002_399_751_580_330, 2]),
            ["bound accepts.a[0]"]
        );
        // 3·k alone is past the bound, from a clean quotient, though the
        // remainder fails its range (in the order the failures occur).
        assert_eq!(
            l3_failures(text, &[9_007_199_254_740_991, 9]),
            ["membership accepts.a[1] 9", "bound accepts.a[0]"]
        );
    }

    #[test]
    fn a_quotient_no_term_reads_meets_the_bound() {
        // The remainder is 0, but the quotient, bound with it, is past the
        // bound.
        assert_eq!(
            l3_failures(
                "contract: {for_some: {h: {domain: int}}, accepts: {a: [h, [$mod, h, 1/1000]]}}",
                &[10_000_000_000_000, 1],
            ),
            ["bound accepts.a[1]"]
        );
    }

    #[test]
    fn a_part_out_of_range_fails_at_the_first_term_that_writes_it() {
        let text =
            "contract: {for_some: {h: {domain: int}}, accepts: {a: [[$div, h, 4], [$mod, h, 4]]}}";
        assert_eq!(l3_failures(text, &[3, 40]), ["membership accepts.a[1] 40"]);
        // No term writes the remainder: it fails at the division's first
        // term, with its own value.
        let text = "contract: {for_some: {h: {domain: int}}, accepts: {a: [[$div, h, 4], [$add, h, [$div, h, 4]]]}}";
        assert_eq!(l3_failures(text, &[2, 15]), ["membership accepts.a[0] 5"]);
        // A `$ceil` writes the negation of its quotient.
        let text = "contract: {for_some: {h: {domain: rat}}, accepts: {a: [[$ceil, h], [$mod, [$neg, h], 1]]}}";
        assert_eq!(l3_failures(text, &[3, 1]), ["membership accepts.a[1] 1"]);
    }

    #[test]
    fn a_power_is_inverted_at_the_call_by_an_exact_root_or_log() {
        let l5 = |text: &str, givens: &[i64]| failures_at(crate::profile::Level::L5, text, givens);
        let root = "contract: {for_some: {h: {domain: int, ge: 1}}, accepts: {x: [[$add, [$pow, h, 2], 1]]}}";
        assert!(l5(root, &[10]).is_empty());
        // No root of 6: `inverse` at the power, with the value it must take.
        assert_eq!(l5(root, &[7]), ["inverse accepts.x[0].$add[0] 6"]);
        // A root of 0 is 0, which fails h's own membership.
        assert_eq!(l5(root, &[1]), ["membership for_some.h 0"]);
        // A negative exponent has no root of 0.
        let reciprocal = "contract: {for_some: {r: {domain: rat, gt: 0}}, accepts: {x: [[$add, [$pow, r, -2], 1]]}}";
        assert_eq!(l5(reciprocal, &[1]), ["inverse accepts.x[0].$add[0] 0"]);
        assert!(l5(reciprocal, &[5]).is_empty());
        // No log of 6 by 2.
        let log = "contract: {for_some: {n: {domain: int}}, accepts: {x: [[$pow, 2, n]]}}";
        assert_eq!(l5(log, &[6]), ["inverse accepts.x[0] 6"]);
        assert!(l5(log, &[8]).is_empty());
    }

    #[test]
    fn a_power_s_requirement_at_the_call_fails_as_membership_at_its_operand() {
        let l5 = |text: &str, givens: &[i64]| failures_at(crate::profile::Level::L5, text, givens);
        // w's sign isn't known: its exponent must be odd. The way stops at
        // the requirement: no `inverse`, and w has no value.
        let root = "contract: {for_some: {k: {domain: int}, w: {domain: int}}, accepts: {x: [k, [$pow, w, k]]}}";
        assert_eq!(l5(root, &[2, 4]), ["membership accepts.x[1].$pow[1] 2"]);
        assert_eq!(l5(root, &[2, 5]), ["membership accepts.x[1].$pow[1] 2"]);
        assert!(l5(root, &[3, 8]).is_empty());
        assert_eq!(l5(root, &[3, 9]), ["inverse accepts.x[1] 9"]);
        // A log's base must be positive and not 1.
        let log = "contract: {for_some: {c: {domain: int}, n: {domain: int}}, accepts: {x: [c, [$pow, c, n]]}}";
        assert_eq!(l5(log, &[1, 1]), ["membership accepts.x[1].$pow[0] 1"]);
        assert!(l5(log, &[3, 9]).is_empty());
        let log = "contract: {for_some: {c: {domain: int}, n: {domain: int}}, accepts: {x: [[$add, c, 3], [$pow, c, n]]}}";
        assert_eq!(l5(log, &[1, 4]), ["membership accepts.x[1].$pow[0] -2"]);
    }

    fn l2() -> crate::profile::Profile {
        crate::profile::Profile::of_level(crate::profile::Level::L2)
    }

    #[test]
    fn a_block_is_solved_once_for_all_its_unknowns() {
        let sys = system(
            "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, w], [$sub, h, w]]}}",
        );
        let crate::determine::Determination::Solvable(r) = crate::determine::determine(&sys, &l2())
        else {
            panic!()
        };
        let r = r.unsplit().expect("the determination splits nothing");
        let givens = [vec![Rat::from(5), Rat::from(1)]];
        let mut ev = Evaluator::with_call(
            &sys,
            &[],
            CallInputs {
                givens: &givens,
                defs: &r.defs,
            },
        );
        assert_eq!(ev.var(VarId(0)), Val::clean(Rat::from(3)));
        assert_eq!(ev.var(VarId(1)), Val::clean(Rat::from(2)));
        assert_eq!(ev.blocks.len(), 1);
    }

    #[test]
    fn a_singular_block_fails_at_its_first_equation() {
        // Singular where n is 4; n is tainted where x[0] is below 1.
        let sys = system(
            "contract: {for_some: {n: {domain: int}, s: {domain: rat}, t: {domain: rat}},
              accepts: {x: [n], p: [[$sub, s, t], [$add, s, [$mul, [$sub, n, 5], t]]]}}",
        );
        let crate::determine::Determination::Solvable(r) = crate::determine::determine(&sys, &l2())
        else {
            panic!()
        };
        let r = r.unsplit().expect("the determination splits nothing");
        let failures = |n: i64| {
            let givens = [vec![Rat::from(n)], vec![Rat::from(4), Rat::from(2)]];
            let mut ev = Evaluator::with_call(
                &sys,
                &[],
                CallInputs {
                    givens: &givens,
                    defs: &r.defs,
                },
            );
            let s = ev.var(VarId(1));
            (
                s.value,
                ev.failures()
                    .iter()
                    .map(|f| (f.check.name(), f.at.to_string(), f.reported))
                    .collect::<Vec<_>>(),
            )
        };
        assert_eq!(failures(6), (Some(Rat::from(3)), vec![]));
        assert_eq!(
            failures(4),
            (
                None,
                vec![("determinacy", "accepts.p[0]".to_string(), true)]
            )
        );
    }

    #[test]
    fn a_block_reads_every_value_its_equations_read() {
        // t's coefficient reads d through a divisor: with d = 0 the divisor's
        // requirement fails, and t has no value; with x[0] below 1, d is
        // tainted, and so is t, though its value is computed.
        let sys = system(
            "contract: {for_some: {d: {domain: rat}, t: {domain: rat}}, accepts: {x: [[$add, d, 1], [$add, t, [$ratio, t, d]]]}}",
        );
        let crate::determine::Determination::Solvable(r) = crate::determine::determine(&sys, &l2())
        else {
            panic!()
        };
        let r = r.unsplit().expect("the determination splits nothing");
        let solve = |x0: i64| {
            let givens = [vec![Rat::from(x0), Rat::from(4)]];
            let mut ev = Evaluator::with_call(
                &sys,
                &[],
                CallInputs {
                    givens: &givens,
                    defs: &r.defs,
                },
            );
            let t = ev.var(VarId(1));
            let reported: Vec<String> = ev
                .failures()
                .iter()
                .filter(|f| f.reported)
                .map(|f| format!("{} {}", f.check.name(), f.at))
                .collect();
            (t, reported)
        };
        assert_eq!(solve(2), (Val::clean(Rat::from(2)), vec![]));
        assert_eq!(
            solve(1),
            (
                Val::none(),
                vec!["membership accepts.x[1].$add[1].$ratio[1]".to_string()]
            )
        );
        let (t, reported) = solve(-1);
        // d = -2: t - t/2 = 4.
        assert_eq!(t.value, Some(Rat::from(8)));
        assert!(t.tainted);
        assert_eq!(reported, ["membership accepts.x[0]"]);
    }

    #[test]
    fn a_block_s_variable_past_the_bound_fails_at_its_entry() {
        // h - w = B and 2w - h = a₀: w = a₀ + B and h = a₀ + 2B, both past
        // the bound.
        let sys = system(
            "contract: {for_some: {h: {domain: rat}, w: {domain: rat}}, rules: {r: [$eq, [$sub, h, w], 9007199254740991]},
              accepts: {a: [[$sub, [$mul, 2, w], h]]}}",
        );
        let crate::determine::Determination::Solvable(r) = crate::determine::determine(&sys, &l2())
        else {
            panic!()
        };
        let r = r.unsplit().expect("the determination splits nothing");
        assert_eq!(r.blocks.len(), 1);
        let givens = [vec![Rat::from(1)]];
        let mut ev = Evaluator::with_call(
            &sys,
            &[],
            CallInputs {
                givens: &givens,
                defs: &r.defs,
            },
        );
        assert_eq!(ev.var(VarId(0)), Val::none());
        assert_eq!(ev.var(VarId(1)), Val::none());
        let failed: Vec<(String, &str, bool)> = ev
            .failures()
            .iter()
            .map(|f| (f.at.to_string(), f.check.name(), f.reported))
            .collect();
        assert_eq!(
            failed,
            [
                ("for_some.h".to_string(), "bound", true),
                ("for_some.w".to_string(), "bound", true),
            ]
        );
    }

    /// An operand of a fold in a law: small, near 2³⁰, or near the bound, of
    /// either sign, never zero.
    fn fold_operand() -> impl proptest::strategy::Strategy<Value = i64> {
        use proptest::prelude::*;
        let b = crate::rational::BOUND;
        (
            prop_oneof![1i64..20, (1i64 << 29)..(1i64 << 31), (b - 4)..=b],
            any::<bool>(),
        )
            .prop_map(|(n, neg)| if neg { -n } else { n })
    }

    proptest::proptest! {
        /// Inversion through a fold agrees with forward evaluation, the bound
        /// included: from the given value a `$add` or a `$mul` takes forward with
        /// `h`'s value, the solve gives `h` that value exactly when forward
        /// evaluation of the fold has a value, every partial result bounded;
        /// otherwise `h` has none, with a `bound` failure at the fold's term.
        #[test]
        fn a_solve_through_a_fold_agrees_with_forward_evaluation(
            values in proptest::collection::vec(fold_operand(), 3),
            h in fold_operand(),
            at in 0usize..4,
            product in proptest::bool::ANY,
        ) {
            let mut names = vec!["a", "b", "c"];
            names.insert(at, "h");
            let op = if product { "$mul" } else { "$add" };
            let text = format!(
                "contract: {{for_some: {{h: {{domain: rat}}, a: {{domain: rat}}, b: {{domain: rat}}, c: {{domain: rat}}}},
                  accepts: {{x: [a, b, c, [{op}, {}]]}}}}",
                names.join(", ")
            );
            let sys = system(&text);
            let crate::determine::Determination::Solvable(r) = crate::determine::determine(&sys, &l2()) else {
                return Err(proptest::test_runner::TestCaseError::fail(text));
            };
            let r = r.unsplit().expect("the determination splits nothing");
            // The witness, in the order of for_some: h, a, b, c.
            let witness: Vec<Rat> = std::iter::once(h).chain(values.iter().copied()).map(Rat::from).collect();
            let fold = sys.accepts[0].dims[3].term;
            let mut forward = Evaluator::with_witness(&sys, &[], &witness);
            let forward_value = forward.term(fold).value;
            // The exact value, which must be given.
            let exact = names
                .iter()
                .map(|n| Rat::from(match *n { "h" => h, "a" => values[0], "b" => values[1], _ => values[2] }))
                .reduce(|x, y| if product { x * y } else { x + y })
                .unwrap();
            if !exact.is_bounded() {
                return Ok(());
            }
            let givens = [witness[1..].iter().cloned().chain(std::iter::once(exact)).collect::<Vec<_>>()];
            let mut ev = Evaluator::with_call(&sys, &[], CallInputs { givens: &givens, defs: &r.defs });
            let got = ev.var(VarId(0)).value;
            match forward_value {
                Some(_) => proptest::prop_assert_eq!(got, Some(Rat::from(h)), "{}", text),
                None => {
                    proptest::prop_assert_eq!(got, None, "{}", text);
                    proptest::prop_assert!(
                        ev.failures().iter().any(|f| f.check == Check::Bound && f.at.to_string() == "accepts.x[3]"),
                        "{}: {:?}", text, ev.failures()
                    );
                }
            }
        }
        /// Elimination agrees with substitution: the values a block gives
        /// satisfy each of its equations, evaluated forward, whatever the
        /// given values; unless a value on the way is past the bound.
        #[test]
        fn elimination_agrees_with_substitution(
            text in proptest::prop_oneof![crate::testing::blocks(), crate::testing::case(), crate::testing::quasi()],
        ) {
            let Ok(case) = read_case(&text) else { return Ok(()) };
            let Ok(resolved) = resolve_case(&case) else { return Ok(()) };
            let sys = resolved.system;
            let l3 = crate::profile::Profile::of_level(crate::profile::Level::L3);
            let crate::determine::Determination::Solvable(r) = crate::determine::determine(&sys, &l3) else {
                return Ok(());
            };
            let r = r.unsplit().expect("the determination splits nothing");
            let params: Vec<Rat> = resolved
                .instances
                .as_ref()
                .map(|list| list[0].values.clone().unwrap())
                .unwrap_or_default();
            for inv in &resolved.invocations {
                let mut ev = Evaluator::with_call(&sys, &params, CallInputs { givens: &inv.shapes, defs: &r.defs });
                for b in &r.blocks {
                    let values = ev.solve_block(b);
                    if values.iter().any(|v| v.value.is_none()) {
                        continue;
                    }
                    if b.unknowns.iter().any(|v| ev.unknown(*v).value.is_none()) {
                        // Past the bound.
                        proptest::prop_assert!(ev.failures().iter().any(|f| f.check == Check::Bound));
                        continue;
                    }
                    for eq in &b.equations {
                        let (lhs, rhs) = match eq {
                            Equation::Dim(d) => {
                                let dim = &sys.accepts[d.shape.0].dims[d.index];
                                (ev.term(dim.term).value, Some(inv.shapes[d.shape.0][d.index].clone()))
                            }
                            Equation::Rule(rule) => {
                                let rel = &sys.rules[rule.0].relation;
                                (ev.term(rel.lhs).value, ev.term(rel.rhs).value)
                            }
                            Equation::Defining(d) => {
                                let c = ev.divisor(*d).value;
                                let k = ev.part(*d, Part::Quotient).value;
                                let m = ev.part(*d, Part::Remainder).value;
                                let rhs = match (c, k, m) {
                                    (Some(c), Some(k), Some(m)) => Some(c * k + m),
                                    _ => None,
                                };
                                (ev.dividend(*d).value, rhs)
                            }
                        };
                        match (lhs, rhs) {
                            (Some(a), Some(b)) => proptest::prop_assert_eq!(a, b, "{}", text),
                            _ => proptest::prop_assert!(
                                ev.failures().iter().any(|f| f.check == Check::Bound),
                                "{}: {:?}", text, ev.failures()
                            ),
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn a_block_s_terms_meet_the_bound() {
        // levels/l2/block_past_bound's terms_past_bound: p = 2⁵² and q = 2⁵² -
        // 1 are within the bound, but [$mul, 3, p] and [$mul, 2, p] are past
        // it, once the block is solved.
        let sys = system(
            "contract: {for_some: {p: {domain: int}, q: {domain: int}},
              accepts: {b: [[$sub, [$sub, [$mul, 3, p], [$mul, 2, p]], q], [$add, p, q]]}}",
        );
        let crate::determine::Determination::Solvable(r) = crate::determine::determine(&sys, &l2())
        else {
            panic!()
        };
        let r = r.unsplit().expect("the determination splits nothing");
        let givens = [vec![Rat::from(1), Rat::from(crate::rational::BOUND)]];
        let mut ev = Evaluator::with_call(
            &sys,
            &[],
            CallInputs {
                givens: &givens,
                defs: &r.defs,
            },
        );
        assert!(ev.var(VarId(0)).value.is_some());
        assert!(ev.var(VarId(1)).value.is_some());
        let failed: Vec<(String, &str, bool)> = ev
            .failures()
            .iter()
            .map(|f| (f.at.to_string(), f.check.name(), f.reported))
            .collect();
        assert_eq!(
            failed,
            [
                ("accepts.b[0].$sub[0].$sub[0]".to_string(), "bound", true),
                ("accepts.b[0].$sub[0].$sub[1]".to_string(), "bound", true),
            ]
        );
    }

    #[test]
    fn a_block_needs_every_value_its_equations_read() {
        // h's coefficient in a[1] is 0, but a[1] reads h: where h is
        // tainted, so are w and z; where h has no value, nor do they, and
        // nothing more is reported.
        let sys = system(
            "contract: {for_some: {h: {domain: int}, d: {domain: int}, w: {domain: rat}, z: {domain: rat}},
              accepts: {x: [[$ratio, 6, h], d], a: [[$add, w, z], [$sub, [$add, w, [$mul, h, d]], [$add, z, [$mul, d, h]]]]}}",
        );
        let crate::determine::Determination::Solvable(r) = crate::determine::determine(&sys, &l2())
        else {
            panic!()
        };
        let r = r.unsplit().expect("the determination splits nothing");
        let solve = |x0: i64| {
            let givens = [
                vec![Rat::from(x0), Rat::from(1)],
                vec![Rat::from(4), Rat::from(2)],
            ];
            let mut ev = Evaluator::with_call(
                &sys,
                &[],
                CallInputs {
                    givens: &givens,
                    defs: &r.defs,
                },
            );
            let w = ev.var(VarId(2));
            let reported: Vec<String> = ev
                .failures()
                .iter()
                .filter(|f| f.reported)
                .map(|f| format!("{} {}", f.check.name(), f.at))
                .collect();
            (w, reported)
        };
        // h = 6 / x₀.
        assert_eq!(solve(3), (Val::clean(Rat::from(3)), vec![]));
        assert_eq!(
            solve(4),
            (
                Val {
                    value: Some(Rat::from(3)),
                    tainted: true
                },
                vec!["membership for_some.h".to_string()]
            )
        );
        // A given of 0 fails the dims' membership, and h has no value.
        assert_eq!(
            solve(0),
            (Val::none(), vec!["membership accepts.x[0]".to_string()])
        );
    }
}
