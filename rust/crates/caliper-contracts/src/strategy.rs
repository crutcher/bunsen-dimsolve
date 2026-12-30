//! Strategies: what a compile may use, and how each plans and runs a solve.
//!
//! A compile takes a [`TargetConfig`] (`spec/stages.md`, The caller's
//! operations): an ordered list of at least one [`Permitted`] strategy, each
//! with its [`Restrictions`], and a [`Select`]. Each strategy that the compile
//! keeps gives the template a section, its plan
//! ([`crate::process::StrategySection`]), and each instance a section of its
//! own, the plan made concrete under the parameter values
//! ([`crate::process::InstanceSection`]). Every strategy here is sufficient for
//! every contract its determination solves, so `select: first` keeps the first
//! strategy listed, and `select: all` every one.
//!
//! This implementation's strategies, each named as the target config writes
//! it:
//!
//! - [`Strategy::Reference`] (`reference`): the reference determination's
//!   assignments and checks in a straight line, with every block solved by
//!   exact elimination at the call. Running it gives the reference report of a
//!   rejection, the failures on the boundary.
//! - [`Strategy::Factored`] (`factored`): the same schedule, but each block
//!   whose coefficients read only constants and parameters ([`factorable`]) is
//!   factored once, at instantiate ([`Factorization`]), and each call only
//!   evaluates its rests and substitutes. Other blocks are solved by
//!   elimination at the call. It gives the reference's reports too.
//! - [`Strategy::FastReject`] (`fast-reject`): the factored plan, run so that a
//!   call stops at the first check that fails and gives the rejection alone,
//!   with no failures and no boundary worked out
//!   ([`crate::process::Rejection::Bare`]).
//!
//! Every strategy gives the same outcomes (`spec/stages.md`, rule 5): an
//! accepted call has the same witness and shapes in each, and a call that one
//! rejects, every one rejects. This implementation guarantees `diagnostics`,
//! so a bare rejection is run again through the reference strategy to give the
//! reference report ([`crate::process::ProcessInstance::try_invoke`]).

use std::fmt;

use crate::{
    affine::Block,
    eval::Evaluator,
    poly,
    rational::Rat,
    system::System,
};

/// A strategy: a way of planning and running solves, with the code that runs
/// its plans.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Strategy {
    /// The reference strategy: the reference determination's assignments and
    /// checks, in a straight line, with each block solved by elimination at
    /// the call.
    Reference,
    /// The reference's schedule, with each block whose coefficients read only
    /// constants and parameters factored at instantiate.
    Factored,
    /// The factored plan, stopping at the first failed check, with no report.
    FastReject,
}

impl Strategy {
    /// Every strategy, in the order of their names here.
    pub const ALL: [Strategy; 3] = [
        Strategy::Reference,
        Strategy::Factored,
        Strategy::FastReject,
    ];

    /// The strategy's name, as a target config writes it.
    ///
    /// ```
    /// use caliper_contracts::strategy::Strategy;
    ///
    /// assert_eq!(Strategy::FastReject.name(), "fast-reject");
    /// ```
    pub fn name(self) -> &'static str {
        match self {
            Strategy::Reference => "reference",
            Strategy::Factored => "factored",
            Strategy::FastReject => "fast-reject",
        }
    }

    /// The strategy a name names; `None` when it names none.
    ///
    /// ```
    /// use caliper_contracts::strategy::Strategy;
    ///
    /// assert_eq!(Strategy::parse("factored"), Some(Strategy::Factored));
    /// assert_eq!(Strategy::parse("fastest"), None);
    /// ```
    pub fn parse(name: &str) -> Option<Strategy> {
        Strategy::ALL.into_iter().find(|s| s.name() == name)
    }

    /// Whether its plan factors blocks at instantiate.
    pub fn factors(self) -> bool {
        matches!(self, Strategy::Factored | Strategy::FastReject)
    }

    /// Whether a call it rejects gives the rejection alone, with no report.
    pub fn is_bare(self) -> bool {
        self == Strategy::FastReject
    }
}

impl fmt::Display for Strategy {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// What a target config may restrict of a strategy. A strategy's restrictions
/// are each implementation's own; this implementation's strategies take none,
/// so a strategy is sufficient for every contract its determination solves.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Restrictions;

/// A strategy a target config permits, with its restrictions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Permitted {
    /// The strategy.
    pub strategy: Strategy,
    /// Its restrictions.
    pub restrictions: Restrictions,
}

impl From<Strategy> for Permitted {
    /// A strategy with no restrictions.
    fn from(strategy: Strategy) -> Permitted {
        Permitted {
            strategy,
            restrictions: Restrictions,
        }
    }
}

/// Which sections a compile keeps.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Select {
    /// That of the first sufficient strategy in list order.
    #[default]
    First,
    /// One from every sufficient strategy, in list order.
    All,
}

impl Select {
    /// Its name, as a target config writes it: `first` or `all`.
    pub fn name(self) -> &'static str {
        match self {
            Select::First => "first",
            Select::All => "all",
        }
    }

    /// The select a name names; `None` when it names none.
    ///
    /// ```
    /// use caliper_contracts::strategy::Select;
    ///
    /// assert_eq!(Select::parse("all"), Some(Select::All));
    /// assert_eq!(Select::parse("some"), None);
    /// ```
    pub fn parse(name: &str) -> Option<Select> {
        [Select::First, Select::All]
            .into_iter()
            .find(|s| s.name() == name)
    }
}

/// Why a target config can't be made.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TargetError {
    /// It lists no strategy.
    NoStrategy,
    /// A name that names no strategy.
    UnknownStrategy(String),
    /// A name that names no select.
    UnknownSelect(String),
}

impl fmt::Display for TargetError {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        let names: Vec<&str> = Strategy::ALL.iter().map(|s| s.name()).collect();
        match self {
            TargetError::NoStrategy => write!(f, "a target config lists at least one strategy"),
            TargetError::UnknownStrategy(s) => write!(
                f,
                "`{s}` is not a strategy: the strategies are {}",
                names.join(", ")
            ),
            TargetError::UnknownSelect(s) => {
                write!(f, "`{s}` is not a select: it is `first` or `all`")
            }
        }
    }
}

impl std::error::Error for TargetError {}

/// What a compile may use: its strategies, in order of preference, each with
/// its restrictions, at least one; and which sections it keeps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TargetConfig {
    strategies: Vec<Permitted>,
    select: Select,
}

impl Default for TargetConfig {
    /// The reference strategy alone.
    fn default() -> TargetConfig {
        TargetConfig::of(&[Strategy::Reference], Select::First)
    }
}

impl TargetConfig {
    /// A target config of strategies, in order, and a select.
    ///
    /// # Errors
    ///
    /// [`TargetError::NoStrategy`] when `strategies` is empty.
    pub fn try_new(
        strategies: Vec<Permitted>,
        select: Select,
    ) -> Result<TargetConfig, TargetError> {
        if strategies.is_empty() {
            return Err(TargetError::NoStrategy);
        }
        Ok(TargetConfig { strategies, select })
    }

    /// A target config of strategies with no restrictions, in order, and a
    /// select.
    ///
    /// # Panics
    ///
    /// When `strategies` is empty.
    ///
    /// ```
    /// use caliper_contracts::strategy::{
    ///     Select,
    ///     Strategy,
    ///     TargetConfig,
    /// };
    ///
    /// let t = TargetConfig::of(
    ///     &[Strategy::Factored, Strategy::Reference],
    ///     Select::All,
    /// );
    /// assert_eq!(
    ///     t.to_string(),
    ///     "strategies: factored, reference; select: all"
    /// );
    /// ```
    pub fn of(
        strategies: &[Strategy],
        select: Select,
    ) -> TargetConfig {
        TargetConfig::try_new(
            strategies.iter().map(|s| Permitted::from(*s)).collect(),
            select,
        )
        .unwrap_or_else(|e| panic!("{e}"))
    }

    /// A target config from its written form: strategy names, separated by
    /// commas, and a select's name.
    ///
    /// # Errors
    ///
    /// A [`TargetError`] for a name that names nothing, or an empty list.
    ///
    /// ```
    /// use caliper_contracts::strategy::{
    ///     Select,
    ///     Strategy,
    ///     TargetConfig,
    ///     TargetError,
    /// };
    ///
    /// let t = TargetConfig::try_parse("fast-reject,reference", "first").unwrap();
    /// assert_eq!(
    ///     t,
    ///     TargetConfig::of(
    ///         &[Strategy::FastReject, Strategy::Reference],
    ///         Select::First
    ///     )
    /// );
    /// assert_eq!(
    ///     TargetConfig::try_parse("quick", "first"),
    ///     Err(TargetError::UnknownStrategy("quick".into()))
    /// );
    /// assert_eq!(
    ///     TargetConfig::try_parse("", "all"),
    ///     Err(TargetError::NoStrategy)
    /// );
    /// ```
    pub fn try_parse(
        strategies: &str,
        select: &str,
    ) -> Result<TargetConfig, TargetError> {
        let select =
            Select::parse(select).ok_or_else(|| TargetError::UnknownSelect(select.to_string()))?;
        let strategies = strategies
            .split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(|s| {
                Strategy::parse(s)
                    .map(Permitted::from)
                    .ok_or_else(|| TargetError::UnknownStrategy(s.to_string()))
            })
            .collect::<Result<Vec<Permitted>, TargetError>>()?;
        TargetConfig::try_new(strategies, select)
    }

    /// The strategies, in order: never empty.
    pub fn strategies(&self) -> &[Permitted] {
        &self.strategies
    }

    /// Which sections a compile keeps.
    pub fn select(&self) -> Select {
        self.select
    }
}

impl fmt::Display for TargetConfig {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        let names: Vec<&str> = self.strategies.iter().map(|p| p.strategy.name()).collect();
        write!(
            f,
            "strategies: {}; select: {}",
            names.join(", "),
            self.select.name()
        )
    }
}

/// Whether a block can be factored at instantiate: every coefficient, and every
/// divisor of a `$ratio` over an unknown, reads only constants and parameters,
/// so its whole coefficient matrix is known once the parameters are.
///
/// A coefficient written with a variable bound at the call is not, even when
/// its value doesn't depend on the variable, as `[$add, k, [$sub, n, n]]`: such
/// a block is solved by elimination at the call.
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
///     strategy::factorable,
/// };
///
/// let case = read_case(
///     "contract: {params: {k: {domain: int}}, for_some: {n: {domain: int}, h: {domain: int}, w: {domain: int},
///                 u: {domain: int}, v: {domain: int}},
///                 accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w]], b: [n, [$add, u, [$mul, n, v]], [$sub, u, v]]}}\ninstances: {}",
/// )
/// .unwrap();
/// let sys = resolve_case(&case).unwrap().system;
/// let Determination::Solvable(r) = determine(&sys, &implemented_profile()) else { panic!() };
/// let r = r.unsplit().expect("the determination splits nothing");
/// let factorable: Vec<bool> = r.blocks.iter().map(|b| factorable(&sys, b)).collect();
/// assert_eq!(factorable, [true, false]);
/// ```
pub fn factorable(
    sys: &System,
    block: &Block,
) -> bool {
    block.forms.iter().all(|f| {
        f.coefficients
            .iter()
            .all(|(_, products)| products.iter().all(|p| p.parts.is_empty()))
            && f.coefficients
                .iter()
                .flat_map(|(_, products)| products.iter().flat_map(|p| p.terms()))
                .chain(f.divisors.iter().copied())
                .all(|t| sys.term(t).bt.is_parameter_time())
    })
}

/// A block's coefficient matrix, factored: its inverse, exact. Solving the
/// block is then one product with the values that its rests and given dims
/// take at the call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Factorization {
    inverse: Vec<Vec<Rat>>,
}

impl Factorization {
    /// Factors a square matrix of rationals; `None` when it is singular.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     rational::Rat,
    ///     strategy::Factorization,
    /// };
    ///
    /// let r = |n: i64| Rat::from(n);
    /// // h + 2w and h - w.
    /// let f = Factorization::of(&[vec![r(1), r(2)], vec![r(1), r(-1)]]).unwrap();
    /// assert_eq!(f.solve(&[r(6), r(3)]), [r(4), r(1)]);
    /// assert_eq!(
    ///     Factorization::of(&[vec![r(1), r(1)], vec![r(2), r(2)]]),
    ///     None
    /// );
    /// ```
    ///
    /// # Panics
    ///
    /// When the matrix is not square.
    pub fn of(matrix: &[Vec<Rat>]) -> Option<Factorization> {
        let n = matrix.len();
        let columns = (0..n)
            .map(|j| {
                let unit = (0..n)
                    .map(|i| if i == j { Rat::one() } else { Rat::zero() })
                    .collect();
                poly::solve(matrix.to_vec(), unit)
            })
            .collect::<Option<Vec<Vec<Rat>>>>()?;
        let inverse = (0..n)
            .map(|i| (0..n).map(|j| columns[j][i].clone()).collect())
            .collect();
        Some(Factorization { inverse })
    }

    /// The solution `x` of `m · x = rhs`, for the matrix `m` it factors.
    ///
    /// # Panics
    ///
    /// When `rhs` is not as long as the matrix.
    pub fn solve(
        &self,
        rhs: &[Rat],
    ) -> Vec<Rat> {
        assert_eq!(rhs.len(), self.inverse.len(), "one value for each row");
        self.inverse
            .iter()
            .map(|row| {
                row.iter()
                    .zip(rhs)
                    .fold(Rat::zero(), |acc, (a, b)| acc + a.clone() * b.clone())
            })
            .collect()
    }
}

/// Factors a factorable block under parameter values: its coefficient matrix,
/// evaluated as the reference's elimination at the call would, and inverted.
/// `None` when that evaluation fails a check, a coefficient has no value, a
/// divisor over an unknown is 0, or the matrix is singular: the block is then
/// solved by elimination at the call, which meets the same failure there.
///
/// ```
/// use caliper_contracts::{
///     determine::{
///         Determination,
///         determine,
///         implemented_profile,
///     },
///     rational::Rat,
///     read::read_case,
///     resolve::resolve_case,
///     strategy::factor,
/// };
///
/// let case = read_case(
///     "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}},
///                 accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w]]}}\ninstances: {}",
/// )
/// .unwrap();
/// let sys = resolve_case(&case).unwrap().system;
/// let Determination::Solvable(r) = determine(&sys, &implemented_profile()) else { panic!() };
/// let r = r.unsplit().expect("the determination splits nothing");
/// let f = factor(&sys, &[Rat::from(2)], &r.blocks[0]).unwrap();
/// // h + 2w = 6, h - w = 3.
/// assert_eq!(f.solve(&[Rat::from(6), Rat::from(3)]), [Rat::from(4), Rat::from(1)]);
/// // Singular where k is -1.
/// assert_eq!(factor(&sys, &[Rat::from(-1)], &r.blocks[0]), None);
/// ```
pub fn factor(
    sys: &System,
    params: &[Rat],
    block: &Block,
) -> Option<Factorization> {
    let mut ev = Evaluator::with_params(sys, params);
    for f in &block.forms {
        for d in &f.divisors {
            let v = ev.term(*d);
            if v.tainted || v.value.as_ref().is_none_or(Rat::is_zero) {
                return None;
            }
        }
    }
    let (matrix, tainted) = ev.block_coefficients(block);
    if tainted || !ev.failures().is_empty() {
        return None;
    }
    Factorization::of(&matrix?)
}

#[cfg(test)]
mod tests {
    use std::{
        collections::{
            BTreeMap,
            BTreeSet,
        },
        path::PathBuf,
    };

    use proptest::{
        prelude::*,
        strategy::{
            Strategy as _,
            ValueTree,
        },
        test_runner::TestRunner,
    };

    use super::{
        Strategy,
        *,
    };
    use crate::{
        determine::{
            Determination,
            implemented_profile,
        },
        eval::{
            CallInputs,
            Check,
        },
        process::{
            InstanceOutcome,
            InvocationOutcome,
            ProcessInvocation,
            ProcessTemplate,
            Rejection,
        },
        profile::Profile,
        read::read_case,
        resolve::resolve_case,
    };

    fn compile(
        text: &str,
        target: TargetConfig,
    ) -> ProcessTemplate {
        let case = read_case(text).unwrap();
        let system = resolve_case(&case).unwrap().system;
        ProcessTemplate::compile(case.contract, system, &implemented_profile(), target)
    }

    fn alone(s: Strategy) -> TargetConfig {
        TargetConfig::of(&[s], Select::First)
    }

    fn given(shapes: &[&[i64]]) -> ProcessInvocation {
        ProcessInvocation {
            shapes: shapes
                .iter()
                .map(|s| s.iter().map(|v| Rat::from(*v)).collect())
                .collect(),
        }
    }

    /// A rejection's failures, printed; or `bare`, or the witness of an
    /// acceptance.
    fn printed(outcome: &InvocationOutcome) -> Vec<String> {
        match outcome {
            InvocationOutcome::Accepted(s) => {
                s.witness.iter().map(|(n, v)| format!("{n}={v}")).collect()
            }
            InvocationOutcome::Rejected(Rejection::Bare) => vec!["bare".into()],
            InvocationOutcome::Rejected(r @ (Rejection::Reported(_) | Rejection::Cases { .. })) => {
                r.failures()
                    .unwrap_or_default()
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
        }
    }

    /// Each strategy alone's own outcome for a call, printed, in the order of
    /// [`Strategy::ALL`].
    fn under_each(
        text: &str,
        params: &[i64],
        call: &ProcessInvocation,
    ) -> Vec<Vec<String>> {
        Strategy::ALL
            .iter()
            .map(|s| {
                let t = compile(text, alone(*s));
                let InstanceOutcome::Instantiated(i) =
                    t.instantiate(params.iter().map(|v| Rat::from(*v)).collect())
                else {
                    panic!("not instantiated")
                };
                printed(&i.invoke_section(0, call))
            })
            .collect()
    }

    const FACTORED: &str = "
contract:
  params: {k: {domain: int}}
  for_some: {n: {domain: int, ge: 2}, h: {domain: int}, w: {domain: int}, u: {domain: int}, v: {domain: int}}
  accepts: {m: [n], a: [[$add, h, [$mul, k, w], n], [$sub, h, w]], b: [[$add, u, [$mul, n, v]], [$sub, u, v]]}
instances: {}
";

    #[test]
    fn a_block_over_parameters_is_factored_at_instantiate() {
        // a's coefficients read k: factored. b's read n: solved at the call.
        let t = compile(FACTORED, alone(Strategy::Factored));
        let section = &t.sections()[0];
        assert_eq!(section.strategy(), Strategy::Factored);
        assert_eq!(section.plans[0].factor.len(), 1);
        assert_eq!(
            section.plans[0].factor[0].unknowns,
            [
                crate::system::Unknown::Var(crate::system::VarId(1)),
                crate::system::Unknown::Var(crate::system::VarId(2))
            ]
        );
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![Rat::from(2)]) else {
            panic!()
        };
        assert_eq!(i.sections()[0].factored()[0].len(), 1);
        // The reference strategy factors nothing.
        let r = compile(FACTORED, TargetConfig::default());
        assert!(r.sections()[0].plans[0].factor.is_empty());
        // n = 2: h + 2w = 6, h - w = 3; u + 2v = 7, u - v = 1.
        let call = given(&[&[2], &[8, 3], &[7, 1]]);
        let want = ["h=4", "n=2", "u=3", "v=2", "w=1"]
            .map(String::from)
            .to_vec();
        assert_eq!(
            under_each(FACTORED, &[2], &call),
            [want.clone(), want.clone(), want]
        );
    }

    #[test]
    fn a_block_singular_at_instantiate_leaves_the_instance_unsolvable() {
        // k = -1: a's block is singular. No strategy instantiates it.
        for s in Strategy::ALL {
            let t = compile(FACTORED, alone(s));
            assert_eq!(
                t.instantiate(vec![Rat::from(-1)]),
                InstanceOutcome::Unsolvable {
                    free: vec!["h".into(), "w".into()]
                },
                "{s}"
            );
        }
        let case = read_case(FACTORED).unwrap();
        let sys = resolve_case(&case).unwrap().system;
        let Determination::Solvable(r) = crate::determine::determine(&sys, &implemented_profile())
        else {
            panic!()
        };
        let r = r.unsplit().expect("the determination splits nothing");
        assert!(factor(&sys, &[Rat::from(-1)], &r.blocks[0]).is_none());
        assert!(factor(&sys, &[Rat::from(2)], &r.blocks[0]).is_some());
    }

    #[test]
    fn a_tainted_rest_taints_a_factored_block() {
        // n = 1 fails its membership, and a's rest reads it: h and w are
        // tainted, so w's membership, which 4/3 fails, is not reported.
        let call = given(&[&[1], &[8, 3], &[7, 1]]);
        let reference = vec!["membership for_some.n 1".to_string()];
        assert_eq!(
            under_each(FACTORED, &[2], &call),
            [reference.clone(), reference, vec!["bare".into()]]
        );
        // A given that fails the dims' membership taints it too.
        let call = given(&[&[2], &[8, 0], &[7, 1]]);
        let reference = vec!["membership accepts.a[1] 0".to_string()];
        assert_eq!(
            under_each(FACTORED, &[2], &call),
            [reference.clone(), reference, vec!["bare".into()]]
        );
    }

    #[test]
    fn a_factored_block_s_value_past_the_bound_fails_at_its_entry() {
        // h - w = B and h/2 + w = B: h = 4B/3, past the bound.
        let text = "
contract:
  for_some: {h: {domain: rat}, w: {domain: rat}}
  accepts: {a: [[$sub, h, w], [$add, [$ratio, h, 2], w]]}
";
        let b = crate::rational::BOUND;
        let t = compile(text, alone(Strategy::Factored));
        assert_eq!(t.sections()[0].plans[0].factor.len(), 1);
        let reference = vec!["bound for_some.h".to_string()];
        assert_eq!(
            under_each(text, &[], &given(&[&[b, b]])),
            [reference.clone(), reference, vec!["bare".into()]]
        );
        // Just inside: h = 4·3/3 = 4, w = 1.
        let accepted = ["h=4", "w=1"].map(String::from).to_vec();
        assert_eq!(
            under_each(text, &[], &given(&[&[3, 3]])),
            [accepted.clone(), accepted.clone(), accepted]
        );
    }

    #[test]
    fn a_bare_rejection_is_run_again_through_the_reference_strategy() {
        let call = given(&[&[2], &[9, 3], &[7, 1]]);
        // h + 2w = 7, h - w = 3: w = 4/3, h = 13/3.
        let reference = ["membership for_some.h 13/3", "membership for_some.w 4/3"]
            .map(String::from)
            .to_vec();
        // With no reference section kept, the reference plan is made from the
        // shared part.
        for target in [
            alone(Strategy::FastReject),
            TargetConfig::of(&[Strategy::FastReject, Strategy::Factored], Select::All),
        ] {
            let t = compile(FACTORED, target);
            let InstanceOutcome::Instantiated(i) = t.instantiate(vec![Rat::from(2)]) else {
                panic!()
            };
            assert_eq!(printed(&i.invoke_section(0, &call)), ["bare"]);
            assert_eq!(printed(&i.invoke(&call).unwrap()), reference);
            assert_eq!(
                printed(&i.try_invoke_reference(&call).unwrap().unwrap()),
                reference
            );
        }
    }

    #[test]
    fn select_keeps_the_first_strategy_or_every_one() {
        let order = [
            Strategy::FastReject,
            Strategy::Reference,
            Strategy::Factored,
        ];
        let strategies = |t: &ProcessTemplate| -> Vec<Strategy> {
            t.sections().iter().map(|s| s.strategy()).collect()
        };
        let t = compile(FACTORED, TargetConfig::of(&order, Select::First));
        assert_eq!(strategies(&t), [Strategy::FastReject]);
        let t = compile(FACTORED, TargetConfig::of(&order, Select::All));
        assert_eq!(strategies(&t), order);
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![Rat::from(2)]) else {
            panic!()
        };
        let factored: Vec<usize> = i.sections().iter().map(|s| s.factored()[0].len()).collect();
        assert_eq!(factored, [1, 0, 1]);
        // A contract that isn't solvable has no section.
        let t = compile(
            "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$mul, h, w]]}}",
            TargetConfig::of(&order, Select::All),
        );
        assert!(t.sections().is_empty());
        assert_eq!(
            TargetConfig::try_new(vec![], Select::All),
            Err(TargetError::NoStrategy)
        );
        assert_eq!(
            TargetConfig::try_parse("reference", "most"),
            Err(TargetError::UnknownSelect("most".into()))
        );
    }

    /// What a sample of the laws' cases covered.
    #[derive(Debug, Default)]
    struct Coverage {
        /// Calls to an instance with a block factored at instantiate.
        factored: usize,
        /// Of those, calls in which a factored block reads a tainted value.
        tainted: usize,
        /// Of those, calls in which a factored block's value, or a term of its
        /// equations, is past the bound.
        past_bound: usize,
        /// Of those, calls rejected, and accepted.
        rejected: usize,
        accepted: usize,
        /// Instances left unsolvable by a factorable block singular under them.
        singular: usize,
    }

    /// The target configs the laws compare with the reference strategy alone:
    /// each strategy alone, and every one under `all`, with and without the
    /// reference strategy among them. The first is `factored` alone.
    fn targets() -> Vec<TargetConfig> {
        vec![
            alone(Strategy::Factored),
            alone(Strategy::FastReject),
            alone(Strategy::Reference),
            TargetConfig::of(
                &[
                    Strategy::FastReject,
                    Strategy::Factored,
                    Strategy::Reference,
                ],
                Select::All,
            ),
            TargetConfig::of(&[Strategy::Factored, Strategy::FastReject], Select::All),
        ]
    }

    fn instance_printed(o: &InstanceOutcome<'_>) -> String {
        match o {
            InstanceOutcome::Instantiated(_) => "instantiated".into(),
            InstanceOutcome::Invalid { problems } => format!("invalid {problems:?}"),
            InstanceOutcome::Refused(r) => format!("refused {r:?}"),
            InstanceOutcome::Unsolvable { free } => format!("unsolvable {free:?}"),
        }
    }

    /// The laws, over one case: under every target config, each instance has
    /// the reference strategy's outcome; and each call, in every section, the
    /// same outcome, with the same witness and shapes. The reference strategy
    /// and `factored` give the reference report; `fast-reject` gives a bare
    /// rejection, whose rerun gives the reference report exactly. And what the
    /// instance's invoke gives, the rerun included, is the reference's.
    fn every_strategy_agrees(
        text: &str,
        profile: &Profile,
        coverage: &mut Coverage,
    ) -> Result<(), TestCaseError> {
        let Ok(case) = read_case(text) else {
            return Ok(());
        };
        let Ok(resolved) = resolve_case(&case) else {
            return Ok(());
        };
        let compile = |target: TargetConfig| {
            ProcessTemplate::compile(
                case.contract.clone(),
                resolved.system.clone(),
                profile,
                target,
            )
        };
        let reference = compile(TargetConfig::default());
        let others: Vec<ProcessTemplate> = targets().into_iter().map(compile).collect();
        let sys = reference.system();
        // Each instance's values, then the one-shot instance's, which an
        // invocation that names no instance invokes. An instance with
        // problems of its own is invalid, under every strategy alike.
        let mut values: Vec<Option<Vec<Rat>>> = resolved
            .instances
            .iter()
            .flatten()
            .map(|i| i.values.clone().ok())
            .collect();
        values.push(Some(vec![Rat::zero(); sys.params.len()]));
        let one_shot = values.len() - 1;
        for (k, vals) in values.iter().enumerate() {
            let Some(vals) = vals else {
                continue;
            };
            let expected = reference.instantiate(vals.clone());
            for other in &others {
                prop_assert_eq!(
                    instance_printed(&other.instantiate(vals.clone())),
                    instance_printed(&expected),
                    "{} under {}",
                    text,
                    other.target()
                );
            }
            let InstanceOutcome::Instantiated(ri) = &expected else {
                if matches!(expected, InstanceOutcome::Unsolvable { .. })
                    && others[0].sections().first().is_some_and(|s| {
                        s.plans[0]
                            .factor
                            .iter()
                            .any(|b| b.condition && factor(sys, vals, b).is_none())
                    })
                {
                    coverage.singular += 1;
                }
                continue;
            };
            // The case's calls to this instance, and the given values that
            // forward evaluation gives from a witness, which most often are
            // accepted.
            let mut calls: Vec<ProcessInvocation> = resolved
                .invocations
                .iter()
                .filter(|inv| inv.instance.unwrap_or(one_shot) == k)
                .map(|inv| ProcessInvocation {
                    shapes: inv.shapes.clone(),
                })
                .collect();
            let witness: Vec<Rat> = (1..=sys.vars.len() as i64).map(Rat::from).collect();
            let mut forward = Evaluator::with_witness(sys, vals, &witness);
            let shapes: Option<Vec<Vec<Rat>>> = sys
                .accepts
                .iter()
                .map(|s| s.dims.iter().map(|d| forward.term(d.term).value).collect())
                .collect();
            calls.extend(shapes.map(|shapes| ProcessInvocation { shapes }));
            for call in calls {
                let Some(want) = ri.invoke(&call) else {
                    continue;
                };
                for (n, other) in others.iter().enumerate() {
                    let InstanceOutcome::Instantiated(oi) = other.instantiate(vals.clone()) else {
                        unreachable!("the instance outcomes agree")
                    };
                    prop_assert_eq!(
                        oi.invoke(&call),
                        Some(want.clone()),
                        "{} under {}",
                        text,
                        other.target()
                    );
                    for (s, section) in oi.sections().iter().enumerate() {
                        let own = oi.invoke_section(s, &call);
                        match (&want, &own) {
                            (InvocationOutcome::Accepted(_), InvocationOutcome::Accepted(_)) => {
                                prop_assert_eq!(&own, &want, "{}", text)
                            }
                            (
                                InvocationOutcome::Rejected(
                                    Rejection::Reported(_) | Rejection::Cases { .. },
                                ),
                                InvocationOutcome::Rejected(Rejection::Bare),
                            ) if section.strategy() == Strategy::FastReject => {
                                let rerun = oi.try_invoke_reference(&call).unwrap();
                                prop_assert_eq!(rerun, Some(want.clone()), "{}", text);
                            }
                            (
                                InvocationOutcome::Rejected(
                                    Rejection::Reported(_) | Rejection::Cases { .. },
                                ),
                                InvocationOutcome::Rejected(
                                    Rejection::Reported(_) | Rejection::Cases { .. },
                                ),
                            ) if section.strategy() != Strategy::FastReject => {
                                prop_assert_eq!(&own, &want, "{}", text)
                            }
                            _ => prop_assert!(
                                false,
                                "{}: {} gives {:?}, the reference {:?}",
                                text,
                                section.strategy(),
                                own,
                                want
                            ),
                        }
                    }
                    if n == 0 {
                        cover(
                            sys,
                            &reference,
                            &oi.sections()[0],
                            vals,
                            &call,
                            &want,
                            coverage,
                        );
                    }
                }
            }
        }
        Ok(())
    }

    /// Counts what a call to a `factored` section covers.
    fn cover(
        sys: &System,
        reference: &ProcessTemplate,
        section: &crate::process::InstanceSection<'_>,
        params: &[Rat],
        call: &ProcessInvocation,
        outcome: &InvocationOutcome,
        coverage: &mut Coverage,
    ) {
        // A split determination's sections are covered by its own laws.
        if section.section().plans.len() != 1 {
            return;
        }
        let blocks: Vec<&Block> = section.section().plans[0]
            .factor
            .iter()
            .filter(|b| section.factored()[0].contains_key(&b.equations[0]))
            .map(|b| b.as_ref())
            .collect();
        if blocks.is_empty() {
            return;
        }
        coverage.factored += 1;
        let Determination::Solvable(r) = reference.determination() else {
            unreachable!("a section is of a solvable contract")
        };
        let r = r.unsplit().expect("the determination splits nothing");
        let mut ev = Evaluator::with_call(
            sys,
            params,
            CallInputs {
                givens: &call.shapes,
                defs: &r.defs,
            },
        );
        if blocks
            .iter()
            .any(|b| ev.solve_block(b).iter().any(|v| v.tainted))
        {
            coverage.tainted += 1;
        }
        match outcome {
            InvocationOutcome::Accepted(_) => coverage.accepted += 1,
            InvocationOutcome::Rejected(rejection) => {
                coverage.rejected += 1;
                let past = rejection.failures().unwrap_or_default().iter().any(|f| {
                    f.check == Check::Bound
                        && blocks.iter().any(|b| {
                            b.unknowns.iter().any(|u| match u {
                                crate::system::Unknown::Var(v) => sys.vars[v.0].at == f.at,
                                crate::system::Unknown::Part(d, _) => sys.divisions[d.0].at == f.at,
                            }) || b
                                .paths(sys)
                                .iter()
                                .any(|p| f.at.to_string().starts_with(&p.to_string()))
                        })
                });
                if past {
                    coverage.past_bound += 1;
                }
            }
        }
    }

    /// What [`accepted_solves_agree`] saw: calls that some solve accepted,
    /// those of them that another solve rejected with `determinacy` at a
    /// piecewise term, as a case beside an undecided one; calls whose
    /// outcomes differ between L4 and L5; and calls with two solutions in the
    /// box.
    #[derive(Debug, Default)]
    struct Agreement {
        accepted: usize,
        ambiguous: usize,
        levels_differ: usize,
        two_solutions: usize,
    }

    /// Whether a witness, by variable, satisfies the contract at a call:
    /// every variable's membership, every accepted dim's given value, which
    /// is an `int ≥ 1`, every rule, sym and requirement, and every yield an
    /// `int ≥ 1`, with no operand outside its operator's membership.
    fn satisfies(
        sys: &System,
        params: &[Rat],
        w: &[Rat],
        given: &[Vec<Rat>],
    ) -> bool {
        if !sys
            .vars
            .iter()
            .zip(w)
            .all(|(v, x)| v.membership.contains(x))
        {
            return false;
        }
        let mut ev = Evaluator::with_witness(sys, params, w);
        for (shape, g) in sys.accepts.iter().zip(given) {
            for (d, x) in shape.dims.iter().zip(g) {
                if !crate::membership::Membership::int_ge_1().contains(x)
                    || ev.term(d.term).value.as_ref() != Some(x)
                {
                    return false;
                }
            }
        }
        for r in &sys.rules {
            if ev.relation(&r.relation).0 != Some(true) {
                return false;
            }
        }
        for k in 0..sys.syms.len() {
            if ev.sym(crate::system::SymId(k)).value.is_none() {
                return false;
            }
        }
        for d in &sys.requires {
            if d.when.iter().all(|g| ev.relation(g).0 == Some(true))
                && !ev
                    .term(d.term)
                    .value
                    .is_some_and(|q| d.membership.contains(&q))
            {
                return false;
            }
        }
        for shape in &sys.yields {
            for d in &shape.dims {
                if !ev
                    .term(d.term)
                    .value
                    .is_some_and(|y| crate::membership::Membership::int_ge_1().contains(&y))
                {
                    return false;
                }
            }
        }
        ev.failures().is_empty()
    }

    /// The law, over one case: every solve that accepts agrees
    /// (`spec/levels.md`, Principles). At L4 and at L5, under each strategy
    /// alone, every call that two solves accept, the case's own and the one
    /// forward evaluation gives from a chosen witness, gets the same witness.
    /// And with at most two variables, all integers, an accepted witness is
    /// the only one in `[-8, 8]` for each that satisfies the contract.
    fn accepted_solves_agree(
        text: &str,
        chosen: &[i64],
        seen: &mut Agreement,
    ) -> Result<(), TestCaseError> {
        let Ok(case) = read_case(text) else {
            return Ok(());
        };
        let Ok(resolved) = resolve_case(&case) else {
            return Ok(());
        };
        let sys = &resolved.system;
        let params: Vec<Rat> = match resolved.instances.as_ref().and_then(|is| is.first()) {
            Some(i) => match &i.values {
                Ok(values) => values.clone(),
                Err(_) => return Ok(()),
            },
            None => vec![Rat::zero(); sys.params.len()],
        };
        let mut calls: Vec<ProcessInvocation> = resolved
            .invocations
            .iter()
            .filter(|inv| inv.instance.unwrap_or(0) == 0)
            .map(|inv| ProcessInvocation {
                shapes: inv.shapes.clone(),
            })
            .collect();
        if sys.vars.len() <= chosen.len() {
            let witness: Vec<Rat> = chosen[..sys.vars.len()]
                .iter()
                .map(|v| Rat::from(*v))
                .collect();
            let mut forward = Evaluator::with_witness(sys, &params, &witness);
            let shapes: Option<Vec<Vec<Rat>>> = sys
                .accepts
                .iter()
                .map(|s| s.dims.iter().map(|d| forward.term(d.term).value).collect())
                .collect();
            calls.extend(shapes.map(|shapes| ProcessInvocation { shapes }));
        }
        // Each solve's instance, by level and strategy.
        let templates: Vec<(Profile, ProcessTemplate)> = [l4(), l5()]
            .into_iter()
            .flat_map(|profile| {
                [
                    Strategy::Reference,
                    Strategy::Factored,
                    Strategy::FastReject,
                ]
                .map(|s| {
                    let t = ProcessTemplate::compile(
                        case.contract.clone(),
                        sys.clone(),
                        &profile,
                        alone(s),
                    );
                    (profile.clone(), t)
                })
            })
            .collect();
        let instances: Vec<(&Profile, crate::process::ProcessInstance<'_>)> = templates
            .iter()
            .filter_map(|(p, t)| match t.instantiate(params.clone()) {
                InstanceOutcome::Instantiated(i) => Some((p, i)),
                _ => None,
            })
            .collect();
        let brute = sys.vars.len() <= 2
            && sys
                .vars
                .iter()
                .all(|v| v.membership.domain() == crate::membership::Domain::Int);
        for call in calls {
            let mut accepted: Vec<(String, Vec<(String, Rat)>)> = Vec::new();
            let mut ambiguous = false;
            let mut by_level: BTreeMap<String, BTreeSet<bool>> = BTreeMap::new();
            for (profile, i) in &instances {
                for (s, section) in i.sections().iter().enumerate() {
                    let label = format!("{} {}", profile.label(), section.strategy());
                    let outcome = i.invoke_section(s, &call);
                    by_level
                        .entry(profile.label())
                        .or_default()
                        .insert(matches!(outcome, InvocationOutcome::Accepted(_)));
                    match outcome {
                        InvocationOutcome::Accepted(solution) => {
                            accepted.push((label, solution.witness));
                        }
                        InvocationOutcome::Rejected(Rejection::Reported(fs))
                            if fs.len() == 1
                                && fs[0].check == Check::Determinacy
                                && fs[0].at.to_string().starts_with("accepts.x[")
                                && !fs[0].at.to_string().contains('$') =>
                        {
                            ambiguous = true;
                        }
                        _ => {}
                    }
                }
            }
            if let Some((first, want)) = accepted.first() {
                for (label, got) in &accepted[1..] {
                    prop_assert_eq!(
                        got,
                        want,
                        "{}: {} and {} accept {:?}",
                        text,
                        first,
                        label,
                        call.shapes
                    );
                }
                seen.accepted += 1;
                if ambiguous {
                    seen.ambiguous += 1;
                }
            }
            if by_level.len() == 2 && by_level.values().collect::<BTreeSet<_>>().len() == 2 {
                seen.levels_differ += 1;
            }
            if !brute {
                continue;
            }
            let range: Vec<Rat> = (-8i64..=8).map(Rat::from).collect();
            let mut solutions: Vec<Vec<(String, Rat)>> = Vec::new();
            let mut w = vec![Rat::zero(); sys.vars.len()];
            let mut each = |w: &[Rat]| {
                if satisfies(sys, &params, w, &call.shapes) {
                    let mut named: Vec<(String, Rat)> = sys
                        .vars
                        .iter()
                        .zip(w)
                        .filter(|(v, _)| v.witness == crate::membership::Witness::Public)
                        .map(|(v, x)| (v.name.clone(), x.clone()))
                        .collect();
                    named.sort_by(|a, b| a.0.cmp(&b.0));
                    solutions.push(named);
                }
            };
            match sys.vars.len() {
                1 => {
                    for x in &range {
                        w[0] = x.clone();
                        each(&w);
                    }
                }
                2 => {
                    for x in &range {
                        for y in &range {
                            w[0] = x.clone();
                            w[1] = y.clone();
                            each(&w);
                        }
                    }
                }
                _ => {}
            }
            solutions.sort();
            solutions.dedup();
            if solutions.len() > 1 {
                seen.two_solutions += 1;
            }
            if let Some((label, want)) = accepted.first() {
                for other in &solutions {
                    prop_assert_eq!(
                        other,
                        want,
                        "{}: {} accepts {:?}, which has another solution",
                        text,
                        label,
                        call.shapes
                    );
                }
            }
        }
        Ok(())
    }

    /// The law over [`accepted_solves_agree`]'s coverage: of a fixed sample,
    /// enough calls are accepted, enough are rejected as ambiguous beside a
    /// solve that holds, enough have two solutions, and enough differ
    /// between L4 and L5, for the law to say something.
    #[test]
    fn the_agreement_law_covers_undecided_cases() {
        let mut runner = TestRunner::deterministic();
        let mut seen = Agreement::default();
        for _ in 0..1500 {
            let text = crate::testing::undecided()
                .new_tree(&mut runner)
                .unwrap()
                .current();
            let chosen: Vec<i64> = prop::collection::vec(-3i64..6, 2)
                .new_tree(&mut runner)
                .unwrap()
                .current();
            accepted_solves_agree(&text, &chosen, &mut seen).unwrap();
        }
        eprintln!("agreement coverage: {seen:?}");
        assert!(seen.accepted >= 200, "{seen:?}");
        assert!(seen.ambiguous >= 8, "{seen:?}");
        assert!(seen.two_solutions >= 50, "{seen:?}");
        assert!(seen.levels_differ >= 20, "{seen:?}");
    }

    fn l2() -> Profile {
        Profile::of_level(crate::profile::Level::L2)
    }

    fn l3() -> Profile {
        Profile::of_level(crate::profile::Level::L3)
    }

    fn l4() -> Profile {
        Profile::of_level(crate::profile::Level::L4)
    }

    fn l5() -> Profile {
        Profile::of_level(crate::profile::Level::L5)
    }

    /// The cases of the conformance corpus, by path.
    fn corpus_cases() -> Vec<PathBuf> {
        fn walk(
            dir: &std::path::Path,
            out: &mut Vec<PathBuf>,
        ) {
            for entry in std::fs::read_dir(dir).unwrap() {
                let path = entry.unwrap().path();
                let name = path.to_string_lossy().to_string();
                if path.is_dir() {
                    walk(&path, out);
                } else if name.ends_with(".yaml")
                    && !name.ends_with(".result.yaml")
                    && !name.ends_with(".read.yaml")
                    && !name.ends_with(".resolve.yaml")
                {
                    out.push(path);
                }
            }
        }
        let mut out = Vec::new();
        walk(
            &std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../conformance-v1"),
            &mut out,
        );
        out.sort();
        out
    }

    #[test]
    fn every_strategy_agrees_over_the_corpus() {
        let cases = corpus_cases();
        assert!(cases.len() >= 50, "{cases:?}");
        let mut coverage = Coverage::default();
        for path in cases {
            let text = std::fs::read_to_string(&path).unwrap();
            if let Err(e) = every_strategy_agrees(&text, &l3(), &mut coverage) {
                panic!("{}: {e}", path.display());
            }
        }
        assert!(coverage.factored >= 10, "{coverage:?}");
        assert!(coverage.rejected >= 5, "{coverage:?}");
        assert!(coverage.accepted >= 5, "{coverage:?}");
        eprintln!("corpus coverage: {coverage:?}");
    }

    /// The laws' coverage: of a fixed sample, enough calls reach a factored
    /// block, among them tainted ones, ones past the bound, rejections and
    /// acceptances, and enough instances are unsolvable under a factorable
    /// block, for the laws over the generator to say something.
    #[test]
    fn the_laws_cover_factored_blocks() {
        let mut runner = TestRunner::deterministic();
        let mut coverage = Coverage::default();
        for _ in 0..1500 {
            let text = crate::testing::wide_blocks()
                .new_tree(&mut runner)
                .unwrap()
                .current();
            every_strategy_agrees(&text, &l2(), &mut coverage).unwrap();
        }
        assert!(coverage.factored >= 600, "{coverage:?}");
        assert!(coverage.tainted >= 150, "{coverage:?}");
        assert!(coverage.past_bound >= 40, "{coverage:?}");
        assert!(coverage.rejected >= 400, "{coverage:?}");
        assert!(coverage.accepted >= 50, "{coverage:?}");
        assert!(coverage.singular >= 20, "{coverage:?}");
        eprintln!("coverage: {coverage:?}");
    }

    /// The laws' coverage at L3: of a fixed sample of division cases, enough
    /// calls are rejected and accepted, and enough reach a factored block,
    /// for the laws over the generator to say something there.
    #[test]
    fn the_laws_cover_divisions() {
        let mut runner = TestRunner::deterministic();
        let mut coverage = Coverage::default();
        for _ in 0..1500 {
            let text = crate::testing::wide_quasi()
                .new_tree(&mut runner)
                .unwrap()
                .current();
            every_strategy_agrees(&text, &l3(), &mut coverage).unwrap();
        }
        assert!(coverage.factored >= 100, "{coverage:?}");
        assert!(coverage.rejected >= 100, "{coverage:?}");
        assert!(coverage.accepted >= 30, "{coverage:?}");
        eprintln!("coverage: {coverage:?}");
    }

    proptest! {
        /// Every strategy gives the same outcomes, alone and under `select:
        /// all`: each instance's, and each call's, with the same witness and
        /// shapes; and the same written results, reports included.
        #[test]
        fn every_strategy_gives_the_same_outcomes(
            text in prop_oneof![
                crate::testing::case(),
                crate::testing::triangular(),
                crate::testing::wide_blocks(),
                crate::testing::wide_quasi(),
            ],
        ) {
            every_strategy_agrees(&text, &l2(), &mut Coverage::default())?;
            every_strategy_agrees(&text, &l3(), &mut Coverage::default())?;
            every_strategy_agrees(&text, &l4(), &mut Coverage::default())?;
        }

        /// Every strategy gives the same outcomes over piecewise terms, split
        /// into cases at L4, among them cases that are undecided.
        #[test]
        fn every_strategy_gives_the_same_outcomes_over_cases(
            text in prop_oneof![crate::testing::piecewise(), crate::testing::undecided()],
        ) {
            every_strategy_agrees(&text, &l4(), &mut Coverage::default())?;
        }

        /// Every strategy gives the same outcomes over powers, inverted by
        /// exact roots and logs at L5, and over the contracts of the other
        /// levels' laws at L5.
        #[test]
        fn every_strategy_gives_the_same_outcomes_at_l5(
            text in prop_oneof![
                3 => crate::testing::powers(),
                1 => crate::testing::piecewise(),
                1 => crate::testing::undecided(),
                1 => crate::testing::wide_quasi(),
                1 => crate::testing::wide_blocks(),
            ],
        ) {
            every_strategy_agrees(&text, &l5(), &mut Coverage::default())?;
        }

        /// Every solve that accepts agrees: whenever L4 and L5, or two
        /// strategies, both accept a call, they give the same witness, and
        /// with two integer variables, it is the call's only solution in the
        /// box searched.
        #[test]
        fn every_solve_that_accepts_agrees(
            text in prop_oneof![
                4 => crate::testing::undecided(),
                1 => crate::testing::piecewise(),
                1 => crate::testing::powers(),
            ],
            chosen in prop::collection::vec(prop_oneof![3 => -3i64..6, 1 => -8i64..9], 4),
        ) {
            accepted_solves_agree(&text, &chosen, &mut Agreement::default())?;
        }

        /// A `fast-reject` rejection has no failures, and run again through
        /// the reference strategy, it gives the reference strategy's failures
        /// exactly.
        #[test]
        fn a_fast_rejection_is_bare_and_its_rerun_is_the_reference_report(
            text in prop_oneof![crate::testing::wide_blocks(), crate::testing::wide_quasi()],
        ) {
            let Ok(case) = read_case(&text) else { return Ok(()) };
            let Ok(resolved) = resolve_case(&case) else { return Ok(()) };
            let compile = |target| {
                ProcessTemplate::compile(case.contract.clone(), resolved.system.clone(), &l3(), target)
            };
            let fast = compile(alone(Strategy::FastReject));
            let reference = compile(TargetConfig::default());
            if fast.sections().is_empty() {
                return Ok(());
            }
            let params = resolved.instances.as_ref().unwrap()[0].values.clone().unwrap();
            let (InstanceOutcome::Instantiated(f), InstanceOutcome::Instantiated(r)) =
                (fast.instantiate(params.clone()), reference.instantiate(params))
            else {
                return Ok(());
            };
            for inv in &resolved.invocations {
                let call = ProcessInvocation { shapes: inv.shapes.clone() };
                let want = r.invoke_section(0, &call);
                match f.invoke_section(0, &call) {
                    InvocationOutcome::Rejected(Rejection::Bare) => {
                        prop_assert!(want.clone() != InvocationOutcome::Rejected(Rejection::Bare));
                        prop_assert!(matches!(want, InvocationOutcome::Rejected(Rejection::Reported(_))), "{}", text);
                        prop_assert_eq!(f.invoke(&call), Some(want), "{}", text);
                    }
                    InvocationOutcome::Rejected(Rejection::Reported(fs)) => {
                        prop_assert!(false, "{}: a fast rejection reports {:?}", text, fs)
                    }
                    accepted => prop_assert_eq!(accepted, want, "{}", text),
                }
            }
        }
    }
}
