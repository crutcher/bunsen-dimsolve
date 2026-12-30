//! The caller's operations: compile, instantiate and invoke.
//!
//! A [`ProcessTemplate`] is a compiled contract (`spec/stages.md`, The caller's
//! operations): its shared part (the source, the names and the system, the
//! [`Signature`], the [`CompleteTemplate`] with prune's marks, the
//! [`TargetConfig`]) and its strategy sections. A [`ProcessInstance`] is a
//! template with parameter values, checked against the parameter domain, with
//! the determinacy conditions holding and no quotient made 0 by them
//! ([`InstanceOutcome`]), and a section for each of the template's. A caller's
//! values that are not yet checked, as names and numbers or text, are
//! [`GivenParams`]: instantiating them checks them first, and values that
//! break the format make the instance `invalid`. Invoking an
//! instance with a [`ProcessInvocation`], the values of the accepted shapes,
//! gives a [`ProcessSolution`] or a [`Rejection`].
//!
//! A template's [`StrategySection`] holds its strategy's generic plan: a
//! straight-line [`Schedule`] of assignments and checks from the reference
//! determination, and the blocks the strategy factors at instantiate. An
//! [`InstanceSection`] holds the plan made concrete: those blocks, factored
//! ([`crate::strategy`]). Running a section's plan on a call is one
//! [`Evaluator`] pass over the schedule. The reference strategy and `factored`
//! compute the reference report of a rejection, the failures on the boundary,
//! as they go; `fast-reject` stops at the first failed check and gives a bare
//! rejection, which [`ProcessInstance::try_invoke`] runs again through the
//! reference strategy, so that every report this implementation gives is the
//! reference's.

use std::{
    collections::{
        BTreeMap,
        BTreeSet,
    },
    fmt,
    sync::Arc,
};

pub use crate::strategy::{
    Permitted,
    Restrictions,
    Select,
    Strategy,
    TargetConfig,
};
use crate::{
    affine::{
        Block,
        Coefficients,
    },
    case::Contract,
    determine::{
        Case,
        Determination,
        Reference,
        Solved,
        Unsupported,
        try_determine,
    },
    eval::{
        CallInputs,
        Check,
        Def,
        Evaluator,
        Failure,
    },
    expr::Rel,
    membership::Witness,
    path::Path,
    problem::{
        ProblemCode,
        Problems,
    },
    profile::Profile,
    rational::Rat,
    resolve::param_values,
    strategy::{
        Factorization,
        factor,
        factorable,
    },
    system::{
        DimRef,
        DivId,
        Equation,
        RuleId,
        ShapeId,
        SymId,
        System,
        Unknown,
        VarId,
    },
    template::{
        CompleteTemplate,
        Signature,
    },
};

/// One step of a schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// Check a given dim against the implicit membership of dims.
    Given(DimRef),
    /// Assign an unknown from its definition, and check it: a variable's
    /// membership, or a quotient's or a remainder's range.
    Assign(Unknown),
    /// Evaluate a sealed node (`latent`), by its index among its case's
    /// seals, and check its existence condition, when it is a call
    /// requirement.
    Sealed(usize),
    /// Check one of the case's guards (L4), by its index among
    /// [`Case::guards`]: a false one is `rule` at its piecewise term, and the
    /// case is not taken.
    Guard(usize),
    /// Evaluate a sym, and check its declared membership.
    Sym(SymId),
    /// Check an accepted dim that defines no variable: `equality`.
    DimCheck(DimRef),
    /// Check a rule that defines no variable.
    RuleCheck(RuleId),
    /// Check a defining equation that defines nothing: `equality`.
    DefiningCheck(DivId),
    /// Check a declared requirement over call-time values.
    Requires(usize),
    /// Evaluate a yielded dim, and check its implicit membership.
    Yield(ShapeId, usize),
}

/// A plan of one case: the steps of its solve, in order. Each step's
/// operators' requirements are checked as it evaluates them.
#[derive(Clone, Debug, PartialEq)]
pub struct Schedule {
    /// The steps, in order.
    pub steps: Vec<Step>,
}

impl Schedule {
    /// Plans a case: given dims, then assignments round by round, its sealed
    /// nodes, its guards, syms, checks and yields. A quotient or a remainder
    /// bound with its dividend is not assigned: the terms of its division are
    /// evaluated forward, and its defining equation holds.
    fn plan(case: &Case) -> Schedule {
        let sys = &case.system;
        let reference = &case.reference;
        let mut steps = Vec::new();
        for (s, shape) in sys.accepts.iter().enumerate() {
            for index in 0..shape.dims.len() {
                steps.push(Step::Given(DimRef {
                    shape: ShapeId(s),
                    index,
                }));
            }
        }
        for round in &reference.rounds {
            steps.extend(
                round
                    .iter()
                    .filter(|u| !matches!(reference.defs.get(**u), Def::WithDividend(_)))
                    .map(|u| Step::Assign(*u)),
            );
        }
        steps.extend((0..sys.seals.len()).map(Step::Sealed));
        steps.extend((0..case.guards.len()).map(Step::Guard));
        steps.extend((0..sys.syms.len()).map(|s| Step::Sym(SymId(s))));
        steps.extend(reference.dim_checks.iter().map(|d| Step::DimCheck(*d)));
        steps.extend(
            reference
                .defining_checks
                .iter()
                .map(|d| Step::DefiningCheck(*d)),
        );
        steps.extend(
            reference
                .rule_checks
                .iter()
                .filter(|r| !sys.rules[r.0].bt.is_parameter_time())
                .map(|r| Step::RuleCheck(*r)),
        );
        steps.extend(
            sys.requires
                .iter()
                .enumerate()
                .filter(|(_, d)| !d.bt.is_parameter_time())
                .map(|(i, _)| Step::Requires(i)),
        );
        for (s, shape) in sys.yields.iter().enumerate() {
            for index in 0..shape.dims.len() {
                steps.push(Step::Yield(ShapeId(s), index));
            }
        }
        Schedule { steps }
    }
}

/// A strategy's plan of one case: its schedule, and the blocks it factors at
/// instantiate, in the order bound: none for the reference strategy, and
/// every [`factorable`] block for the others.
#[derive(Clone, Debug, PartialEq)]
pub struct CasePlan {
    /// The case's schedule.
    pub schedule: Schedule,
    /// The blocks it factors at instantiate.
    pub factor: Vec<Arc<Block>>,
}

/// A strategy's section of a template: its generic plan, a plan for each
/// case of the determination, in case order.
#[derive(Clone, Debug, PartialEq)]
pub struct StrategySection {
    /// The strategy, with its restrictions.
    pub permitted: Permitted,
    /// Each case's plan, in case order.
    pub plans: Vec<CasePlan>,
}

impl StrategySection {
    /// Plans a solvable contract under a permitted strategy. Every strategy
    /// here is sufficient for every contract its determination solves.
    fn plan(
        permitted: Permitted,
        solved: &Solved,
    ) -> StrategySection {
        let plans = solved
            .cases
            .iter()
            .map(|case| CasePlan {
                schedule: Schedule::plan(case),
                factor: if permitted.strategy.factors() {
                    case.reference
                        .blocks
                        .iter()
                        .filter(|b| factorable(&case.system, b))
                        .cloned()
                        .collect()
                } else {
                    vec![]
                },
            })
            .collect();
        StrategySection { permitted, plans }
    }

    /// The strategy.
    pub fn strategy(&self) -> Strategy {
        self.permitted.strategy
    }
}

/// A compiled contract.
#[derive(Clone, Debug, PartialEq)]
pub struct ProcessTemplate {
    source: Contract,
    system: System,
    profile: Profile,
    signature: Signature,
    determination: Determination,
    template: CompleteTemplate,
    target: TargetConfig,
    sections: Vec<StrategySection>,
}

impl ProcessTemplate {
    /// Compiles a resolved contract at a profile, under a target config:
    /// determine, the complete template with prune's marks, and the plan of
    /// each strategy the target config's select keeps. Every strategy here is
    /// sufficient for every contract its determination solves, so `first`
    /// keeps the first strategy listed, and `all` every one; a contract that
    /// isn't solvable has no section.
    ///
    /// # Errors
    ///
    /// [`Unsupported`] when the profile is beyond this implementation's.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::implemented_profile,
    ///     process::{
    ///         InstanceOutcome,
    ///         InvocationOutcome,
    ///         ProcessInvocation,
    ///         ProcessTemplate,
    ///         TargetConfig,
    ///     },
    ///     rational::Rat,
    ///     read::read_case,
    ///     resolve::resolve_case,
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {params: {tile: {domain: int_ge_1}}, for_some: {b: {domain: int_ge_1}, w: {domain: int}},
    ///                 rules: {wide: [$eq, w, [$mul, b, tile]]}, accepts: {x: [b]}, yields: {y: [w]}}
    /// instances: {i: {tile: 4}}",
    /// )
    /// .unwrap();
    /// let system = resolve_case(&case).unwrap().system;
    /// let template = ProcessTemplate::try_compile(
    ///     case.contract,
    ///     system,
    ///     &implemented_profile(),
    ///     TargetConfig::default(),
    /// )
    /// .unwrap();
    /// let InstanceOutcome::Instantiated(instance) = template.instantiate(vec![Rat::from(4)]) else {
    ///     panic!()
    /// };
    /// let given = ProcessInvocation {
    ///     shapes: vec![vec![Rat::from(3)]],
    /// };
    /// let Some(InvocationOutcome::Accepted(solution)) = instance.invoke(&given) else {
    ///     panic!()
    /// };
    /// assert_eq!(solution.shapes[1].1, [Rat::from(12)]);
    /// ```
    pub fn try_compile(
        source: Contract,
        system: System,
        profile: &Profile,
        target: TargetConfig,
    ) -> Result<ProcessTemplate, Unsupported> {
        let determination = try_determine(&system, profile)?;
        let template = CompleteTemplate::of(&system, &determination);
        let signature = Signature::of(&system);
        let mut sections = Vec::new();
        if let Determination::Solvable(solved) = &determination {
            for permitted in target.strategies() {
                sections.push(StrategySection::plan(*permitted, solved));
                if target.select() == Select::First {
                    break;
                }
            }
        }
        Ok(ProcessTemplate {
            source,
            system,
            profile: profile.clone(),
            signature,
            determination,
            template,
            target,
            sections,
        })
    }

    /// Compiles a resolved contract; the panicking half of [`try_compile`](ProcessTemplate::try_compile).
    ///
    /// # Panics
    ///
    /// With `try_compile`'s error.
    pub fn compile(
        source: Contract,
        system: System,
        profile: &Profile,
        target: TargetConfig,
    ) -> ProcessTemplate {
        ProcessTemplate::try_compile(source, system, profile, target)
            .unwrap_or_else(|e| panic!("{e}"))
    }

    /// The contract, as written.
    pub fn source(&self) -> &Contract {
        &self.source
    }

    /// The purified system.
    pub fn system(&self) -> &System {
        &self.system
    }

    /// The profile it was compiled at.
    pub fn profile(&self) -> &Profile {
        &self.profile
    }

    /// The signature.
    pub fn signature(&self) -> &Signature {
        &self.signature
    }

    /// The determination.
    pub fn determination(&self) -> &Determination {
        &self.determination
    }

    /// The complete template, with prune's marks.
    pub fn template(&self) -> &CompleteTemplate {
        &self.template
    }

    /// The target config it was compiled under.
    pub fn target(&self) -> &TargetConfig {
        &self.target
    }

    /// The strategy sections, in the target config's order.
    pub fn sections(&self) -> &[StrategySection] {
        &self.sections
    }

    /// Instantiates the template with parameter values, by parameter
    /// (`spec/stages.md`, instantiate).
    ///
    /// A value past the bound breaks the format: the instance is invalid,
    /// with `bound` at `$values.<name>` for each such value. Otherwise the
    /// values are checked against the parameter domain, in order: the
    /// memberships, by name; the rules over parameters alone, by name; the
    /// declared requirements over parameters alone, by name; then every implied
    /// rule and the bound of every parameter-time term, by path, a term's bound
    /// before an implied rule at the same path. With `latent`, a sealed node's
    /// existence condition over parameters is an implied rule too, checked on
    /// the value its case seals it with, after the other rules at its path. The
    /// first that fails refuses the instance. A check whose terms have no value
    /// is passed over: a check inside them fails.
    ///
    /// When the determination is solvable, every determinacy condition is
    /// checked next, none left out by pruning: the requirements of inversions,
    /// and the block conditions, each of which must be nonsingular. When some
    /// fail, the instance is unsolvable, and the variables left free are
    /// those whose defining equation or block needs one that fails, and those
    /// defined from them, directly or not. Last, the value each quotient must
    /// take where its divisor is solved for, where the parameters give it and
    /// its numerator's: a case in which one is 0 is dropped, and when every
    /// case is, the instance is refused as vacuous, at the first case's first
    /// such quotient in path order. A quotient whose numerator is known only
    /// at the call is left to the call.
    ///
    /// An instantiated instance has a section for each of the template's: a
    /// strategy that factors blocks factors them here ([`InstanceSection`]).
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::implemented_profile,
    ///     process::{
    ///         InstanceOutcome,
    ///         ProcessTemplate,
    ///         Refusal,
    ///         TargetConfig,
    ///     },
    ///     rational::Rat,
    ///     read::read_case,
    ///     resolve::resolve_case,
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {params: {tile: {domain: int}, k: {domain: rat}}, for_some: {h: {domain: rat}, q: {domain: rat}},
    ///                 rules: {ratio: [$eq, [$ratio, 6, q], k]}, accepts: {a: [[$mul, h, tile]]}}\ninstances: {}",
    /// )
    /// .unwrap();
    /// let system = resolve_case(&case).unwrap().system;
    /// let t = ProcessTemplate::compile(case.contract, system, &implemented_profile(), TargetConfig::default());
    /// let outcome = |tile: i64, k: i64| t.instantiate(vec![Rat::from(tile), Rat::from(k)]);
    /// assert!(matches!(outcome(4, 3), InstanceOutcome::Instantiated(_)));
    /// assert_eq!(outcome(0, 3), InstanceOutcome::Unsolvable { free: vec!["h".into()] });
    /// assert!(matches!(
    ///     outcome(4, 0),
    ///     InstanceOutcome::Refused(Refusal::Vacuous { at }) if at.to_string() == "rules.ratio.$eq[0]"
    /// ));
    /// let huge: Rat = "9007199254740992".parse().unwrap();
    /// let InstanceOutcome::Invalid { problems } = t.instantiate(vec![huge, Rat::from(3)]) else {
    ///     panic!()
    /// };
    /// assert_eq!(problems.iter().next().unwrap().at.to_string(), "$values.tile");
    /// ```
    ///
    /// # Panics
    ///
    /// When `values` doesn't hold one value for each parameter.
    pub fn instantiate(
        &self,
        values: Vec<Rat>,
    ) -> InstanceOutcome<'_> {
        let sys = &self.system;
        assert_eq!(
            values.len(),
            sys.params.len(),
            "one value for each parameter"
        );
        let mut problems = Problems::default();
        for (p, v) in sys.params.iter().zip(&values) {
            if !v.is_bounded() {
                problems.add(Path::value(&p.name), ProblemCode::Bound);
            }
        }
        if !problems.is_empty() {
            return InstanceOutcome::Invalid { problems };
        }
        if let Some(refusal) = self.refusal(&values) {
            return InstanceOutcome::Refused(refusal);
        }
        let Determination::Solvable(solved) = &self.determination else {
            return InstanceOutcome::Instantiated(ProcessInstance {
                template: self,
                params: values,
                live: vec![],
                sections: vec![],
            });
        };
        // The cases with a guard over parameters that is false are dropped.
        let mut live: Vec<usize> = (0..solved.cases.len())
            .filter(|c| !dropped_under(&solved.cases[*c], &values))
            .collect();
        let mut free: Option<BTreeSet<String>> = None;
        for c in &live {
            let case = &solved.cases[*c];
            if let Some(names) = undetermined_under(&case.system, &case.reference, &values) {
                free.get_or_insert_default().extend(names);
            }
        }
        if let Some(free) = free {
            return InstanceOutcome::Unsolvable {
                free: free.into_iter().collect(),
            };
        }
        // A case in which a quotient that must be nonzero is 0, with its
        // numerator known here, holds for no input, and is dropped.
        let mut vacuous: Vec<Path> = Vec::new();
        live.retain(|c| {
            let case = &solved.cases[*c];
            match vacuous_under(&case.system, &case.reference, &values) {
                Some(at) => {
                    vacuous.push(at);
                    false
                }
                None => true,
            }
        });
        if live.is_empty() {
            // The first case in case order, at its first such quotient.
            let at = vacuous
                .into_iter()
                .next()
                .expect("a case is dropped as vacuous");
            return InstanceOutcome::Refused(Refusal::Vacuous { at });
        }
        let sections = self
            .sections
            .iter()
            .map(|section| InstanceSection::instantiate(solved, &live, &values, section))
            .collect();
        InstanceOutcome::Instantiated(ProcessInstance {
            template: self,
            params: values,
            live,
            sections,
        })
    }

    /// Instantiates the template with a caller's values, not yet checked
    /// (`spec/format.md`, `instances`). They are checked as a case's
    /// instance is: first each value, which must be a number, within the
    /// bound (`not_a_number`, `bound`, at the value); then, when every value
    /// is one, their names, which must be the parameters, each once
    /// (`given_mismatch`, at an unknown name's value, or at the values as a
    /// whole for a parameter missing). Values with problems make the instance
    /// invalid, with them as its report; values without are instantiated, as
    /// [`instantiate`](ProcessTemplate::instantiate) does.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::implemented_profile,
    ///     process::{
    ///         GivenParams,
    ///         GivenValue,
    ///         InstanceOutcome,
    ///         ProcessTemplate,
    ///         TargetConfig,
    ///     },
    ///     rational::Rat,
    ///     read::read_case,
    ///     resolve::resolve_case,
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {params: {tile: {domain: int_ge_1}}, for_some: {h: {domain: int}}, accepts: {a: [[$mul, h, tile]]}}
    /// instances: {}",
    /// )
    /// .unwrap();
    /// let system = resolve_case(&case).unwrap().system;
    /// let t = ProcessTemplate::compile(case.contract, system, &implemented_profile(), TargetConfig::default());
    /// let problems = |given: &GivenParams| match t.instantiate_given(given) {
    ///     InstanceOutcome::Invalid { problems } => problems
    ///         .iter()
    ///         .map(|p| format!("{} {}", p.at, p.code))
    ///         .collect(),
    ///     _ => vec![],
    /// };
    /// let ok = GivenParams::of([("tile", GivenValue::Text("4".into()))]);
    /// assert!(matches!(t.instantiate_given(&ok), InstanceOutcome::Instantiated(_)));
    /// let word = GivenParams::of([("tile", GivenValue::Text("four".into()))]);
    /// assert_eq!(problems(&word), ["$values.tile not_a_number"]);
    /// let typo = GivenParams::of([("tlie", GivenValue::Number(Rat::from(4)))]);
    /// assert_eq!(
    ///     problems(&typo),
    ///     ["$values given_mismatch", "$values.tlie given_mismatch"]
    /// );
    /// ```
    pub fn instantiate_given(
        &self,
        given: &GivenParams,
    ) -> InstanceOutcome<'_> {
        match given.checked(&self.system) {
            Ok(values) => self.instantiate(values),
            Err(problems) => InstanceOutcome::Invalid { problems },
        }
    }

    /// The reference strategy's plan: the template's section when it keeps
    /// one, or planned now from the shared part. `None` when the contract
    /// isn't solvable.
    fn reference_section(&self) -> Option<std::borrow::Cow<'_, StrategySection>> {
        if let Some(s) = self
            .sections
            .iter()
            .find(|s| s.strategy() == Strategy::Reference)
        {
            return Some(std::borrow::Cow::Borrowed(s));
        }
        let Determination::Solvable(solved) = &self.determination else {
            return None;
        };
        Some(std::borrow::Cow::Owned(StrategySection::plan(
            Strategy::Reference.into(),
            solved,
        )))
    }

    fn refusal(
        &self,
        values: &[Rat],
    ) -> Option<Refusal> {
        let sys = &self.system;
        let mut by_name: Vec<usize> = (0..sys.params.len()).collect();
        by_name.sort_by(|a, b| sys.params[*a].name.cmp(&sys.params[*b].name));
        for i in by_name {
            let p = &sys.params[i];
            if !p.membership.contains(&values[i]) {
                return Some(Refusal::Membership {
                    at: Path::value(&p.name),
                    value: values[i].clone(),
                });
            }
        }
        let mut ev = Evaluator::with_params(sys, values);
        let mut rules: Vec<&crate::system::Rule> = sys
            .rules
            .iter()
            .filter(|r| r.bt.is_parameter_time())
            .collect();
        rules.sort_by(|a, b| a.name.cmp(&b.name));
        for r in rules {
            if ev.relation(&r.relation).0 == Some(false) {
                return Some(Refusal::Rule {
                    at: r.relation.at.clone(),
                });
            }
        }
        let mut declared: Vec<&crate::system::Declared> = sys
            .requires
            .iter()
            .filter(|d| d.bt.is_parameter_time())
            .collect();
        declared.sort_by(|a, b| a.name.cmp(&b.name));
        'declared: for d in declared {
            for g in &d.when {
                if ev.relation(g).0 != Some(true) {
                    continue 'declared;
                }
            }
            if let Some(q) = ev.term(d.term).value
                && !d.membership.contains(&q)
            {
                return Some(Refusal::Membership {
                    at: d.at.clone(),
                    value: q,
                });
            }
        }
        // The implied rules and the bounds, merged by path, a bound first,
        // and the existence conditions that are implied rules (`latent`) after
        // the rules at their path, each once.
        enum Late<'s> {
            Bound(&'s crate::system::BoundCheck),
            Implied(&'s crate::system::Requirement),
            Exists(&'s System, &'s crate::system::Seal),
        }
        let mut exists: Vec<(&System, &crate::system::Seal)> = Vec::new();
        if let Determination::Solvable(solved) = &self.determination {
            for case in &solved.cases {
                for seal in &case.system.seals {
                    if let Some(r) = &seal.existence
                        && r.bt.is_parameter_time()
                        && !exists.iter().any(|(_, s)| s.existence == seal.existence)
                    {
                        exists.push((&case.system, seal));
                    }
                }
            }
        }
        let mut late: Vec<(&Path, u8, Late<'_>)> = sys
            .bounds
            .iter()
            .map(|b| (&b.at, 0, Late::Bound(b)))
            .chain(sys.implied.iter().map(|r| (&r.at, 1, Late::Implied(r))))
            .chain(
                exists
                    .into_iter()
                    .map(|(case, seal)| (&seal.at, 2, Late::Exists(case, seal))),
            )
            .collect();
        late.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1)));
        let no_guards = Vec::new();
        'late: for (_, _, check) in late {
            let guards = match &check {
                Late::Bound(b) => &b.guards,
                Late::Implied(r) => &r.guards,
                Late::Exists(..) => &no_guards,
            };
            for g in guards {
                if ev.guard(g).0 != Some(true) {
                    continue 'late;
                }
            }
            match check {
                Late::Bound(b) => {
                    if ev.is_past_bound(b.term) {
                        return Some(Refusal::Bound { at: b.at.clone() });
                    }
                }
                Late::Implied(r) => {
                    if let Some(q) = ev.operand(r.operand).value
                        && !r.membership.contains(&q)
                    {
                        return Some(Refusal::Membership {
                            at: r.at.clone(),
                            value: q,
                        });
                    }
                }
                // The node's value is the one its case seals it with.
                Late::Exists(case, seal) => {
                    let r = seal.existence.as_ref().expect("an existence condition");
                    let mut ev = Evaluator::with_params(case, values);
                    if let Some(q) = ev.term(seal.term).value
                        && !r.membership.contains(&q)
                    {
                        return Some(Refusal::Membership {
                            at: r.at.clone(),
                            value: q,
                        });
                    }
                }
            }
        }
        None
    }
}

/// Why an instance is refused: the check that failed first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// A parameter's membership, at `$values.<name>`; a declared requirement's,
    /// at its entry, with its term's value; or an implied rule's, at its `at`,
    /// with its operand's value.
    Membership {
        /// Where.
        at: Path,
        /// The value that failed.
        value: Rat,
    },
    /// A written rule over parameters, at the rule.
    Rule {
        /// Where.
        at: Path,
    },
    /// A parameter-time term whose value is past the bound, at its term path.
    Bound {
        /// Where.
        at: Path,
    },
    /// No input can be accepted under the values: a quotient whose divisor
    /// is solved for must take the value 0.
    Vacuous {
        /// The quotient's term path; for information only.
        at: Path,
    },
}

impl fmt::Display for Refusal {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        match self {
            Refusal::Membership { at, value } => write!(f, "{value} breaks the membership at {at}"),
            Refusal::Rule { at } => write!(f, "the rule {at} is false"),
            Refusal::Bound { at } => write!(f, "the value of {at} is past the bound"),
            Refusal::Vacuous { at } => {
                write!(f, "no input can be accepted: the quotient {at} must be 0")
            }
        }
    }
}

/// An instance's outcome (`spec/format.md`, An instance's outcome). Its class,
/// the variant, is the strict outcome; what a variant holds is its report.
#[derive(Clone, Debug, PartialEq)]
pub enum InstanceOutcome<'t> {
    /// The values are in the parameter domain, and the accepted shapes
    /// determine every variable under them.
    Instantiated(ProcessInstance<'t>),
    /// The values break the format: a parameter missing or unknown, a value
    /// that isn't a number, or one past the bound.
    Invalid {
        /// The problems, each at a path inside the values: ordered by `at`,
        /// then by code. Never empty.
        problems: Problems,
    },
    /// Legal values that the contract rules out: outside the parameter
    /// domain, or vacuous.
    Refused(Refusal),
    /// Legal values, consistent with the contract, for which the profile
    /// gives no solver: a determinacy condition fails under them, so the
    /// accepted shapes don't determine some variables.
    Unsolvable {
        /// The public variables left free, by name, sorted: empty when every
        /// variable left free is internal.
        free: Vec<String>,
    },
}

/// What a caller gives for a parameter, not yet checked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GivenValue {
    /// A number. It must be within the bound.
    Number(Rat),
    /// Text, read as a number atom (`spec/format.md`, Numbers): an integer,
    /// or `p/q`. Anything else is `not_a_number`.
    Text(String),
}

/// A caller's parameter values, not yet checked: each named, at a path, with
/// the path of the values as a whole, at which a missing parameter is
/// reported. [`ProcessTemplate::instantiate_given`] checks them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GivenParams {
    /// The values as a whole.
    pub at: Path,
    /// Each value: its name, its path and what is given, in the caller's
    /// order.
    pub values: Vec<(String, Path, GivenValue)>,
}

impl GivenParams {
    /// Named values, at `$values`, each at `$values.<name>`.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     process::{
    ///         GivenParams,
    ///         GivenValue,
    ///     },
    ///     rational::Rat,
    /// };
    ///
    /// let given = GivenParams::of([("k", GivenValue::Number(Rat::from(2)))]);
    /// assert_eq!(given.at.to_string(), "$values");
    /// assert_eq!(given.values[0].1.to_string(), "$values.k");
    /// ```
    pub fn of<N: Into<String>>(values: impl IntoIterator<Item = (N, GivenValue)>) -> GivenParams {
        GivenParams {
            at: Path::values(),
            values: values
                .into_iter()
                .map(|(n, v)| {
                    let name = n.into();
                    let at = Path::value(&name);
                    (name, at, v)
                })
                .collect(),
        }
    }

    /// The values, by parameter: each value checked, then, when every one is
    /// a number within the bound, the names.
    fn checked(
        &self,
        sys: &System,
    ) -> Result<Vec<Rat>, Problems> {
        let mut problems = Problems::default();
        let mut numbers = Vec::new();
        for (name, at, value) in &self.values {
            let n = match value {
                GivenValue::Number(n) => Some(n.clone()),
                GivenValue::Text(t) => t.parse::<Rat>().ok(),
            };
            match n {
                None => problems.add(at.clone(), ProblemCode::NotANumber),
                Some(n) if !n.is_bounded() => problems.add(at.clone(), ProblemCode::Bound),
                Some(n) => numbers.push((name.as_str(), at, n)),
            }
        }
        if !problems.is_empty() {
            return Err(problems);
        }
        param_values(sys, &self.at, numbers.iter().map(|(n, p, v)| (*n, *p, v)))
    }
}

/// The variables a reference leaves free under parameter values: those whose
/// defining equation needs a determinacy condition that fails, the unknowns of
/// each block condition that is singular under them, and those defined from
/// them, directly or not, through quotients and remainders too. `None` when
/// it leaves no variable free; otherwise the public ones, by name, sorted,
/// which is empty when every variable it leaves free is internal.
fn undetermined_under(
    sys: &System,
    reference: &Reference,
    values: &[Rat],
) -> Option<Vec<String>> {
    let mut ev = Evaluator::with_params(sys, values);
    let mut free: BTreeSet<Unknown> = BTreeSet::new();
    for c in reference.conditions(sys) {
        if ev
            .operand(c.requirement.operand)
            .value
            .is_some_and(|q| !c.requirement.membership.contains(&q))
        {
            free.insert(c.unknown);
        }
    }
    for b in reference.block_conditions(sys) {
        let mut c = Coefficients::with_params(sys, values);
        if let Some(rows) = c.rows(&b.forms.iter().collect::<Vec<_>>(), &b.unknowns)
            && crate::poly::rank(&rows) < b.unknowns.len()
        {
            free.extend(b.unknowns.iter().copied());
        }
    }
    if free.is_empty() {
        return None;
    }
    // A definition reads only unknowns of earlier rounds, or of its own.
    for round in &reference.rounds {
        for u in round {
            if reference
                .defs
                .get(*u)
                .reads(sys)
                .iter()
                .any(|w| free.contains(w))
            {
                free.insert(*u);
            }
        }
    }
    let vars: Vec<&crate::system::Variable> = free
        .iter()
        .filter_map(|u| match u {
            Unknown::Var(v) => Some(&sys.vars[v.0]),
            Unknown::Part(..) => None,
        })
        .collect();
    if vars.is_empty() {
        return None;
    }
    let mut names: Vec<String> = vars
        .iter()
        .filter(|v| v.witness == Witness::Public)
        .map(|v| v.name.clone())
        .collect();
    names.sort();
    Some(names)
}

/// Whether a case is dropped under parameter values: one of its guards reads
/// only parameters, and is false (`spec/levels.md`, L4, Guards). A guard
/// with a side that has no value doesn't decide.
fn dropped_under(
    case: &Case,
    values: &[Rat],
) -> bool {
    let mut ev = Evaluator::with_params(&case.system, values);
    case.guards
        .iter()
        .any(|g| ev.guard(&g.guard).0 == Some(false))
}

/// The first quotient in path order, among those whose divisor a reference
/// solves for, that must take the value 0 under parameter values, with its
/// numerator known under them too. With a numerator known only at the call,
/// `0/h = 0` may hold for every `h`, and the call decides
/// (`spec/levels.md`, L1).
fn vacuous_under(
    sys: &System,
    reference: &Reference,
    values: &[Rat],
) -> Option<Path> {
    let mut ev = Evaluator::with_params(sys, values);
    reference
        .defs
        .vars
        .iter()
        .chain(reference.defs.parts.iter().flatten())
        .filter_map(|d| match d {
            Def::Inverse(inv) => Some(inv),
            _ => None,
        })
        .flat_map(|inv| ev.quotient_targets(inv))
        .filter(|q| {
            q.quotient.value.as_ref().is_some_and(Rat::is_zero) && q.numerator.value.is_some()
        })
        .map(|q| sys.term(q.term).at.clone())
        .min()
}

/// A template with parameter values in its parameter domain: the cases of its
/// determination that the values don't drop, and a section for each of the
/// template's.
#[derive(Clone, Debug, PartialEq)]
pub struct ProcessInstance<'t> {
    template: &'t ProcessTemplate,
    params: Vec<Rat>,
    live: Vec<usize>,
    sections: Vec<InstanceSection<'t>>,
}

/// A strategy's section of an instance: its template section's plan, made
/// concrete under the parameter values.
#[derive(Clone, Debug, PartialEq)]
pub struct InstanceSection<'t> {
    section: &'t StrategySection,
    factored: Vec<BTreeMap<Equation, Factorization>>,
}

impl<'t> InstanceSection<'t> {
    /// Makes a template section concrete: each block it factors, in each case
    /// the instance keeps, factored under the parameter values. A block that
    /// can't be factored, since its coefficients fail a check or are singular
    /// under them, is left to elimination at the call, which meets the same
    /// failure there. An instantiated instance has none: a parameter-time
    /// check that fails refuses it, and a singular block condition leaves it
    /// unsolvable.
    fn instantiate(
        solved: &Solved,
        live: &[usize],
        params: &[Rat],
        section: &'t StrategySection,
    ) -> InstanceSection<'t> {
        let factored = section
            .plans
            .iter()
            .enumerate()
            .map(|(c, plan)| {
                if !live.contains(&c) {
                    return BTreeMap::new();
                }
                let sys = &solved.cases[c].system;
                plan.factor
                    .iter()
                    .filter_map(|b| factor(sys, params, b).map(|f| (b.equations[0], f)))
                    .collect()
            })
            .collect();
        InstanceSection { section, factored }
    }

    /// The strategy.
    pub fn strategy(&self) -> Strategy {
        self.section.strategy()
    }

    /// The template section it was made from.
    pub fn section(&self) -> &'t StrategySection {
        self.section
    }

    /// The blocks factored at instantiate, by first equation, for each case,
    /// in case order: none for a case the instance drops.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::implemented_profile,
    ///     process::{
    ///         InstanceOutcome,
    ///         ProcessTemplate,
    ///         TargetConfig,
    ///     },
    ///     rational::Rat,
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     strategy::Strategy,
    /// };
    ///
    /// // A block of two equations, whose coefficients are parameters.
    /// let case = read_case(
    ///     "contract: {params: {k: {domain: int}}, for_some: {u: {domain: int}, v: {domain: int}},
    ///                 accepts: {x: [[$add, u, [$mul, k, v]], [$sub, u, v]]}}
    /// instances: {}",
    /// )
    /// .unwrap();
    /// let system = resolve_case(&case).unwrap().system;
    /// let target = TargetConfig::try_new(vec![Strategy::Factored.into()], Default::default()).unwrap();
    /// let template = ProcessTemplate::compile(case.contract, system, &implemented_profile(), target);
    /// let InstanceOutcome::Instantiated(instance) = template.instantiate(vec![Rat::from(2)]) else {
    ///     panic!()
    /// };
    /// let section = &instance.sections()[0];
    /// assert_eq!(section.factored().len(), 1);
    /// assert_eq!(section.factored()[0].len(), 1);
    /// ```
    pub fn factored(&self) -> &[BTreeMap<Equation, Factorization>] {
        &self.factored
    }
}

/// The values of an invocation's accepted shapes, by accepted shape.
#[derive(Clone, Debug, PartialEq)]
pub struct ProcessInvocation {
    /// The given values, in [`System::accepts`] order.
    pub shapes: Vec<Vec<Rat>>,
}

/// An accepted invocation's solution: the witness and every shape, evaluated.
#[derive(Clone, Debug, PartialEq)]
pub struct ProcessSolution {
    /// Every public variable's value, by name, sorted; no internal variable
    /// appears, even by name.
    pub witness: Vec<(String, Rat)>,
    /// Every shape, accepted then yielded, in written order.
    pub shapes: Vec<(String, Vec<Rat>)>,
}

/// Why an invocation is rejected: its report, or none.
#[derive(Clone, Debug, PartialEq)]
pub enum Rejection {
    /// The rejection alone, with no report: a fast strategy's
    /// (`spec/stages.md`, Outcomes and reports).
    Bare,
    /// The failures on the boundary, in order: by `at`, then by check, then by
    /// value, with no value first. Never empty.
    Reported(Vec<Failure>),
    /// No case holds, and the cases share no failure (`spec/levels.md`, L4):
    /// one `cases` failure, at the first piecewise term whose split gave the
    /// cases different pieces, with what the cases taken fix.
    Cases {
        /// The `cases` failure.
        failure: Failure,
        /// Each public variable whose clean values in the cases taken are one
        /// value, with that value, by name, sorted. A variable an undecided
        /// case leaves with no clean value may take any value there, and is
        /// not forced.
        forced: Vec<(String, Rat)>,
        /// The public variables with a clean value in no case taken, sorted,
        /// but for those an undecided case leaves with no clean value.
        inadmissible: Vec<String>,
    },
}

impl Rejection {
    /// The failures it reports; `None` for a bare rejection.
    pub fn failures(&self) -> Option<&[Failure]> {
        match self {
            Rejection::Bare => None,
            Rejection::Reported(fs) => Some(fs),
            Rejection::Cases { failure, .. } => Some(std::slice::from_ref(failure)),
        }
    }
}

/// An invocation's outcome.
#[derive(Clone, Debug, PartialEq)]
pub enum InvocationOutcome {
    /// The process solution.
    Accepted(ProcessSolution),
    /// A rejection, with its report or none.
    Rejected(Rejection),
}

/// An invocation whose given values don't fit the contract's accepted shapes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GivenMismatch;

impl fmt::Display for GivenMismatch {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        f.write_str("the given shapes don't match the accepted shapes")
    }
}

impl std::error::Error for GivenMismatch {}

impl<'t> ProcessInstance<'t> {
    /// The template it was instantiated from.
    pub fn template(&self) -> &'t ProcessTemplate {
        self.template
    }

    /// Its parameter values, by parameter.
    pub fn params(&self) -> &[Rat] {
        &self.params
    }

    /// Its strategy sections, in the template's order.
    pub fn sections(&self) -> &[InstanceSection<'t>] {
        &self.sections
    }

    fn check_fits(
        &self,
        invocation: &ProcessInvocation,
    ) -> Result<(), GivenMismatch> {
        let sys = &self.template.system;
        let fits = invocation.shapes.len() == sys.accepts.len()
            && invocation
                .shapes
                .iter()
                .zip(&sys.accepts)
                .all(|(g, s)| g.len() == s.dims.len());
        if fits { Ok(()) } else { Err(GivenMismatch) }
    }

    /// Invokes the instance: runs the plan of its first section on the given
    /// values. A bare rejection is run again through the reference strategy,
    /// whose report it gives: this implementation guarantees `diagnostics`,
    /// so every rejection it gives has the reference report. `None` when the
    /// instance has no section, because the determination is not solvable.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::implemented_profile,
    ///     process::{
    ///         InstanceOutcome,
    ///         InvocationOutcome,
    ///         ProcessInvocation,
    ///         ProcessTemplate,
    ///         Rejection,
    ///     },
    ///     rational::Rat,
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     strategy::{
    ///         Select,
    ///         Strategy,
    ///         TargetConfig,
    ///     },
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {for_some: {b: {domain: int, ge: 2}}, accepts: {x: [b, b]}}",
    /// )
    /// .unwrap();
    /// let system = resolve_case(&case).unwrap().system;
    /// let target = TargetConfig::of(&[Strategy::FastReject], Select::First);
    /// let t = ProcessTemplate::compile(
    ///     case.contract,
    ///     system,
    ///     &implemented_profile(),
    ///     target,
    /// );
    /// let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
    ///     panic!()
    /// };
    /// let given = ProcessInvocation {
    ///     shapes: vec![vec![Rat::from(2), Rat::from(3)]],
    /// };
    /// // The section alone gives the rejection, with no report.
    /// assert_eq!(
    ///     i.invoke_section(0, &given),
    ///     InvocationOutcome::Rejected(Rejection::Bare)
    /// );
    /// // Invoking runs it again through the reference strategy.
    /// let Some(InvocationOutcome::Rejected(Rejection::Reported(fs))) =
    ///     i.invoke(&given)
    /// else {
    ///     panic!()
    /// };
    /// assert_eq!(fs[0].at.to_string(), "accepts.x[1]");
    /// ```
    ///
    /// # Errors
    ///
    /// [`GivenMismatch`] when the invocation doesn't give each accepted shape
    /// with its number of dims.
    ///
    /// # Panics
    ///
    /// When the reference strategy accepts a call that the section rejected:
    /// every strategy gives the same outcomes.
    pub fn try_invoke(
        &self,
        invocation: &ProcessInvocation,
    ) -> Result<Option<InvocationOutcome>, GivenMismatch> {
        if self.sections.is_empty() {
            self.check_fits(invocation)?;
            return Ok(None);
        }
        match self.try_invoke_section(0, invocation)? {
            InvocationOutcome::Rejected(Rejection::Bare) => {
                let rerun = self.try_invoke_reference(invocation)?;
                assert!(
                    matches!(
                        rerun,
                        Some(InvocationOutcome::Rejected(
                            Rejection::Reported(_) | Rejection::Cases { .. }
                        ))
                    ),
                    "the reference strategy rejects a call another strategy rejects"
                );
                Ok(rerun)
            }
            outcome => Ok(Some(outcome)),
        }
    }

    /// Invokes the instance; the panicking half of [`try_invoke`](ProcessInstance::try_invoke).
    ///
    /// # Panics
    ///
    /// With `try_invoke`'s error.
    pub fn invoke(
        &self,
        invocation: &ProcessInvocation,
    ) -> Option<InvocationOutcome> {
        self.try_invoke(invocation)
            .unwrap_or_else(|e| panic!("{e}"))
    }

    /// Runs one section's plan on the given values, and gives its own
    /// outcome: a `fast-reject` section's rejection is bare.
    ///
    /// # Errors
    ///
    /// [`GivenMismatch`] when the invocation doesn't give each accepted shape
    /// with its number of dims.
    ///
    /// # Panics
    ///
    /// When there is no section `index`.
    pub fn try_invoke_section(
        &self,
        index: usize,
        invocation: &ProcessInvocation,
    ) -> Result<InvocationOutcome, GivenMismatch> {
        self.check_fits(invocation)?;
        let section = &self.sections[index];
        Ok(run(
            self.solved(),
            &self.live,
            &self.params,
            &section.section.plans,
            &section.factored,
            section.strategy().is_bare(),
            &invocation.shapes,
        ))
    }

    /// Runs one section's plan; the panicking half of
    /// [`try_invoke_section`](ProcessInstance::try_invoke_section).
    ///
    /// # Panics
    ///
    /// With `try_invoke_section`'s error, or when there is no section `index`.
    pub fn invoke_section(
        &self,
        index: usize,
        invocation: &ProcessInvocation,
    ) -> InvocationOutcome {
        self.try_invoke_section(index, invocation)
            .unwrap_or_else(|e| panic!("{e}"))
    }

    /// Runs the reference strategy's plan on the given values, whether or not
    /// the template keeps its section: the slow path that reports a
    /// rejection. `None` when the determination is not solvable.
    ///
    /// # Errors
    ///
    /// [`GivenMismatch`] when the invocation doesn't give each accepted shape
    /// with its number of dims.
    pub fn try_invoke_reference(
        &self,
        invocation: &ProcessInvocation,
    ) -> Result<Option<InvocationOutcome>, GivenMismatch> {
        self.check_fits(invocation)?;
        Ok(self.template.reference_section().map(|section| {
            let none = vec![BTreeMap::new(); section.plans.len()];
            run(
                self.solved(),
                &self.live,
                &self.params,
                &section.plans,
                &none,
                false,
                &invocation.shapes,
            )
        }))
    }

    /// The cases of the instance's determination that its parameter values
    /// don't drop, by index in case order: none when the determination is
    /// not solvable.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::implemented_profile,
    ///     process::{
    ///         InstanceOutcome,
    ///         ProcessTemplate,
    ///         TargetConfig,
    ///     },
    ///     rational::Rat,
    ///     read::read_case,
    ///     resolve::resolve_case,
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {params: {pad: {domain: int, ge: 0}}, for_some: {h: {domain: int, ge: 1}},
    ///                 accepts: {x: [[$if, [$gt, pad, 0], [$add, h, pad], h]]}}
    /// instances: {}",
    /// )
    /// .unwrap();
    /// let system = resolve_case(&case).unwrap().system;
    /// let template =
    ///     ProcessTemplate::compile(case.contract, system, &implemented_profile(), TargetConfig::default());
    /// let live = |pad: i64| match template.instantiate(vec![Rat::from(pad)]) {
    ///     InstanceOutcome::Instantiated(i) => i.live().to_vec(),
    ///     other => panic!("{other:?}"),
    /// };
    /// assert_eq!(live(2), [0]);
    /// assert_eq!(live(0), [1]);
    /// ```
    pub fn live(&self) -> &[usize] {
        &self.live
    }

    fn solved(&self) -> &'t Solved {
        match &self.template.determination {
            Determination::Solvable(s) => s,
            _ => unreachable!("an instance with sections has a solvable determination"),
        }
    }
}

/// What one case's run gives (`spec/levels.md`, L4, At a call): whether it
/// is taken, whether any check failed and whether a failure refutes it, its
/// failures, each public variable's value, and its solution when no check
/// failed.
pub(crate) struct CaseRun {
    /// Whether none of its guards is false of the values it computes.
    pub(crate) taken: bool,
    /// Whether a check failed.
    pub(crate) failed: bool,
    /// Whether a failure on the boundary refutes the case
    /// ([`Evaluator::refutes`]). Unknown, and `false`, in a bare run.
    pub(crate) refuting: bool,
    /// The failures on the boundary, in order, each once.
    pub(crate) reported: Vec<Failure>,
    /// Each public variable's value, by name, sorted.
    pub(crate) public: Vec<(String, crate::eval::Val)>,
    /// The solution, when no check failed.
    pub(crate) solution: Option<ProcessSolution>,
}

impl CaseRun {
    /// Whether the case holds: it is taken, and none of its checks fails.
    pub(crate) fn holds(&self) -> bool {
        self.taken && !self.failed
    }

    /// Whether the case is refuted: it is not taken, or a failure on its
    /// boundary refutes it. Every solution in it would fail too.
    pub(crate) fn refuted(&self) -> bool {
        !self.taken || (self.failed && self.refuting)
    }

    /// Whether the case is undecided: it is taken and doesn't hold, and every
    /// failure on its boundary is undecided. It may hold a solution its way
    /// didn't reach.
    pub(crate) fn undecided(&self) -> bool {
        self.taken && self.failed && !self.refuting
    }
}

/// Runs a case's schedule on the given values, with the blocks factored ahead
/// of the call. Unless `bare`, it computes the failures on the boundary as it
/// goes; when `bare`, it stops at the first step in which a check fails.
pub(crate) fn run_case(
    case: &Case,
    params: &[Rat],
    schedule: &Schedule,
    factored: &BTreeMap<Equation, Factorization>,
    bare: bool,
    givens: &[Vec<Rat>],
) -> CaseRun {
    let sys: &System = &case.system;
    let mut ev = Evaluator::with_call(
        sys,
        params,
        CallInputs {
            givens,
            defs: &case.reference.defs,
        },
    )
    .with_factored(factored);
    if bare {
        ev = ev.stopping_at_first_failure();
    }
    let mut yields: Vec<Vec<Option<Rat>>> = sys
        .yields
        .iter()
        .map(|s| vec![None; s.dims.len()])
        .collect();
    let mut taken = true;
    for step in &schedule.steps {
        taken &= run_step(case, &mut ev, *step, &mut yields);
        if bare && ev.failed() {
            return CaseRun {
                taken,
                failed: true,
                refuting: false,
                reported: vec![],
                public: vec![],
                solution: None,
            };
        }
    }
    let mut public: Vec<(String, crate::eval::Val)> = sys
        .vars
        .iter()
        .enumerate()
        .filter(|(_, v)| v.witness == Witness::Public)
        .map(|(i, v)| (v.name.clone(), ev.var(VarId(i))))
        .collect();
    public.sort_by(|a, b| a.0.cmp(&b.0));
    if !ev.failed() {
        let witness = public
            .iter()
            .map(|(n, v)| {
                let value = v
                    .value
                    .clone()
                    .expect("an accepted invocation's variables have values");
                (n.clone(), value)
            })
            .collect();
        let mut shapes: Vec<(String, Vec<Rat>)> = sys
            .accepts
            .iter()
            .zip(givens)
            .map(|(s, g)| (s.name.clone(), g.clone()))
            .collect();
        for (s, values) in sys.yields.iter().zip(yields) {
            let values = values
                .into_iter()
                .map(|v| v.expect("an accepted invocation's yields have values"))
                .collect();
            shapes.push((s.name.clone(), values));
        }
        return CaseRun {
            taken,
            failed: false,
            refuting: false,
            reported: vec![],
            public,
            solution: Some(ProcessSolution { witness, shapes }),
        };
    }
    let mut reported: Vec<Failure> = ev
        .failures()
        .iter()
        .filter(|f| f.reported)
        .cloned()
        .collect();
    reported
        .sort_by(|a, b| (&a.at, a.check.name(), &a.value).cmp(&(&b.at, b.check.name(), &b.value)));
    reported.dedup();
    assert!(
        bare || !reported.is_empty(),
        "a case whose check fails reports a failure on the boundary"
    );
    CaseRun {
        taken,
        failed: true,
        refuting: ev.refutes(),
        reported,
        public,
        solution: None,
    }
}

/// Runs every case an instance keeps on the given values, each by its plan,
/// with the blocks factored ahead of the call, and gives the outcome
/// (`spec/levels.md`, L4, At a call). When one case holds and every other is
/// refuted, the invocation is accepted, with its solution. Otherwise it is
/// rejected: when `bare`, with the rejection alone; when several hold, with
/// `determinacy` at the piecewise term where the first two part; when one
/// holds and another is undecided, with `determinacy` where it and the first
/// undecided case part; when none holds, with the failures that every case
/// taken reports, or, when none is taken, that every case reports; and when
/// no failure is shared, with one `cases` failure, and what the cases taken
/// fix, where an undecided case fixes nothing of a variable it leaves with no
/// clean value.
///
/// A bare run stops at its first failure, which doesn't say whether the case
/// is refuted: beside a case that holds, each other case that failed is run
/// again in full to tell.
pub(crate) fn run(
    solved: &Solved,
    live: &[usize],
    params: &[Rat],
    plans: &[CasePlan],
    factored: &[BTreeMap<Equation, Factorization>],
    bare: bool,
    givens: &[Vec<Rat>],
) -> InvocationOutcome {
    let mut runs: Vec<(usize, CaseRun)> = live
        .iter()
        .map(|c| {
            let run = run_case(
                &solved.cases[*c],
                params,
                &plans[*c].schedule,
                &factored[*c],
                bare,
                givens,
            );
            (*c, run)
        })
        .collect();
    let holding: Vec<usize> = runs
        .iter()
        .filter(|(_, r)| r.holds())
        .map(|(c, _)| *c)
        .collect();
    if let [one] = holding[..] {
        // The first other case, in case order, that is not refuted.
        let undecided = runs.iter().find_map(|(c, r)| {
            if *c == one || r.refuted() {
                return None;
            }
            let undecided = if bare {
                run_case(
                    &solved.cases[*c],
                    params,
                    &plans[*c].schedule,
                    &factored[*c],
                    false,
                    givens,
                )
                .undecided()
            } else {
                r.undecided()
            };
            undecided.then_some(*c)
        });
        let Some(other) = undecided else {
            let (_, run) = runs.swap_remove(
                runs.iter()
                    .position(|(c, _)| *c == one)
                    .expect("a case that holds ran"),
            );
            return InvocationOutcome::Accepted(run.solution.expect("a case that holds is solved"));
        };
        if bare {
            return InvocationOutcome::Rejected(Rejection::Bare);
        }
        let at = solved
            .parting(&[one, other])
            .expect("two cases part")
            .clone();
        return InvocationOutcome::Rejected(Rejection::Reported(vec![Failure {
            check: Check::Determinacy,
            at,
            value: None,
            reported: true,
        }]));
    }
    if bare {
        return InvocationOutcome::Rejected(Rejection::Bare);
    }
    if holding.len() > 1 {
        let at = solved
            .parting(&holding[..2])
            .expect("two cases part")
            .clone();
        return InvocationOutcome::Rejected(Rejection::Reported(vec![Failure {
            check: Check::Determinacy,
            at,
            value: None,
            reported: true,
        }]));
    }
    let taken: Vec<&(usize, CaseRun)> = runs.iter().filter(|(_, r)| r.taken).collect();
    let considered: Vec<&(usize, CaseRun)> = if taken.is_empty() {
        runs.iter().collect()
    } else {
        taken.clone()
    };
    let (first, rest) = considered.split_first().expect("an instance keeps a case");
    let shared: Vec<Failure> = first
        .1
        .reported
        .iter()
        .filter(|f| rest.iter().all(|(_, r)| r.reported.contains(f)))
        .cloned()
        .collect();
    if !shared.is_empty() {
        return InvocationOutcome::Rejected(Rejection::Reported(shared));
    }
    let picked: Vec<usize> = considered.iter().map(|(c, _)| *c).collect();
    let at = solved
        .parting(&picked)
        .expect("cases that share no failure part")
        .clone();
    // Each public variable's clean values in the cases taken, and the
    // variables an undecided case leaves with no clean value, which may take
    // any value there.
    let mut clean: BTreeMap<&str, BTreeSet<&Rat>> = BTreeMap::new();
    let mut free: BTreeSet<&str> = BTreeSet::new();
    if let Some((_, r)) = taken.first() {
        for (name, _) in &r.public {
            clean.insert(name, BTreeSet::new());
        }
    }
    for (_, r) in &taken {
        for (name, v) in &r.public {
            match (v.tainted, &v.value) {
                (false, Some(q)) => {
                    clean.entry(name).or_default().insert(q);
                }
                _ if r.undecided() => {
                    free.insert(name);
                }
                _ => {}
            }
        }
    }
    clean.retain(|name, _| !free.contains(name));
    let forced = clean
        .iter()
        .filter_map(
            |(name, values)| match values.iter().collect::<Vec<_>>()[..] {
                [one] => Some((name.to_string(), (*one).clone())),
                _ => None,
            },
        )
        .collect();
    let inadmissible = clean
        .iter()
        .filter(|(_, values)| values.is_empty())
        .map(|(name, _)| name.to_string())
        .collect();
    InvocationOutcome::Rejected(Rejection::Cases {
        failure: Failure {
            check: Check::Cases,
            at,
            value: None,
            reported: true,
        },
        forced,
        inadmissible,
    })
}

/// Runs one step of a case's schedule: `false` when it is a guard that is
/// false, tainted or not, so that the case is not taken.
fn run_step(
    case: &Case,
    ev: &mut Evaluator<'_>,
    step: Step,
    yields: &mut [Vec<Option<Rat>>],
) -> bool {
    let sys: &System = &case.system;
    match step {
        Step::Given(d) => {
            ev.given(d);
        }
        Step::Guard(i) => {
            let g = &case.guards[i];
            let (holds, tainted) = ev.guard(&g.guard);
            if holds == Some(false) {
                ev.fail(Check::Rule, g.at.clone(), None, !tainted);
                return false;
            }
        }
        Step::Assign(u) => {
            ev.unknown(u);
        }
        Step::Sealed(i) => {
            ev.term(sys.seals[i].term);
        }
        Step::DefiningCheck(d) => ev.check_defining(d),
        Step::Sym(s) => {
            ev.sym(s);
        }
        Step::DimCheck(d) => {
            let dim = &sys.accepts[d.shape.0].dims[d.index];
            let given = ev.given(d);
            let expr = ev.term(dim.term);
            if let (Some(g), Some(e)) = (&given.value, &expr.value)
                && g != e
            {
                ev.fail(
                    Check::Equality,
                    dim.at.clone(),
                    Some(e.clone()),
                    !given.tainted && !expr.tainted,
                );
            }
        }
        Step::RuleCheck(r) => {
            let rule = &sys.rules[r.0].relation;
            let lhs = ev.term(rule.lhs);
            let rhs = ev.term(rule.rhs);
            let clean = !lhs.tainted && !rhs.tainted;
            if let (Some(a), Some(b)) = (&lhs.value, &rhs.value)
                && !rule.rel.holds(a, b)
            {
                match rule.rel {
                    Rel::Eq => ev.fail(Check::Equality, rule.at.clone(), Some(b.clone()), clean),
                    _ => ev.fail(Check::Rule, rule.at.clone(), None, clean),
                }
            }
        }
        Step::Requires(i) => {
            let d = &sys.requires[i];
            let mut tainted = false;
            let mut applies = true;
            for g in &d.when {
                let (holds, t) = ev.relation(g);
                tainted |= t;
                if holds != Some(true) {
                    applies = false;
                    break;
                }
            }
            if applies {
                let term = ev.term(d.term);
                if let Some(q) = &term.value
                    && !d.membership.contains(q)
                {
                    ev.fail(
                        Check::Membership,
                        d.at.clone(),
                        Some(q.clone()),
                        !tainted && !term.tainted,
                    );
                }
            }
        }
        Step::Yield(s, i) => {
            let dim = &sys.yields[s.0].dims[i];
            let v = ev.term(dim.term);
            let v = ev.check_membership(v, &crate::membership::Membership::int_ge_1(), &dim.at);
            yields[s.0][i] = v.value;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;
    use crate::{
        determine::implemented_profile,
        membership::Membership,
        profile::Level,
        read::read_case,
        resolve::resolve_case,
        strategy::Strategy as Plan,
        system::{
            DivId,
            Part,
        },
    };

    fn template(text: &str) -> (ProcessTemplate, crate::resolve::ResolvedCase) {
        let case = read_case(text).unwrap();
        let resolved = resolve_case(&case).unwrap();
        let t = ProcessTemplate::compile(
            case.contract,
            resolved.system.clone(),
            &implemented_profile(),
            TargetConfig::default(),
        );
        (t, resolved)
    }

    fn failures(outcome: Option<InvocationOutcome>) -> Vec<String> {
        match outcome {
            Some(InvocationOutcome::Rejected(Rejection::Reported(fs))) => fs
                .iter()
                .map(|f| {
                    let v = f
                        .value
                        .as_ref()
                        .map(|v| format!(" {v}"))
                        .unwrap_or_default();
                    format!("{} {}{v}", f.check.name(), f.at)
                })
                .collect(),
            other => panic!("not rejected: {other:?}"),
        }
    }

    fn given(shapes: &[&[i64]]) -> ProcessInvocation {
        ProcessInvocation {
            shapes: shapes
                .iter()
                .map(|s| s.iter().map(|v| Rat::from(*v)).collect())
                .collect(),
        }
    }

    /// A rejection's report, printed: its failures, and, for a `cases`
    /// failure, what the cases taken fix.
    fn report(outcome: Option<InvocationOutcome>) -> Vec<String> {
        match outcome {
            Some(InvocationOutcome::Rejected(Rejection::Cases {
                failure,
                forced,
                inadmissible,
            })) => {
                let forced: Vec<String> = forced.iter().map(|(n, v)| format!("{n}={v}")).collect();
                vec![
                    format!("cases {}", failure.at),
                    format!("forced {}", forced.join(" ")),
                    format!("inadmissible {}", inadmissible.join(" ")),
                ]
            }
            other => failures(other),
        }
    }

    fn witness(outcome: Option<InvocationOutcome>) -> Vec<String> {
        match outcome {
            Some(InvocationOutcome::Accepted(s)) => {
                s.witness.iter().map(|(n, v)| format!("{n}={v}")).collect()
            }
            other => panic!("not accepted: {other:?}"),
        }
    }

    const ABS: &str = "
contract:
  for_some: {w: {domain: int, ge: 1, le: 6}}
  accepts: {x: [[$abs, [$sub, w, 4]]]}
";

    #[test]
    fn every_case_runs_and_one_that_holds_is_accepted() {
        let (t, _) = template(ABS);
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
            panic!()
        };
        // w = 7 fails its membership; w = 1 holds.
        assert_eq!(witness(i.invoke(&given(&[&[3]]))), ["w=1"]);
        // w = 5 and w = 3 both hold.
        assert_eq!(
            failures(i.invoke(&given(&[&[1]]))),
            ["determinacy accepts.x[0]"]
        );
        // w = 9 and w = -1 fail with different values: no failure is shared.
        assert_eq!(
            report(i.invoke(&given(&[&[5]]))),
            ["cases accepts.x[0]", "forced ", "inadmissible w"]
        );
        // The second case's guard, [$lt, 0, 0], is false: the first alone is
        // taken, and reports its failures.
        assert_eq!(
            failures(i.invoke(&given(&[&[0]]))),
            ["membership accepts.x[0] 0"]
        );
    }

    #[test]
    fn with_no_case_taken_the_failures_every_case_reports_are_given() {
        let (t, _) = template(
            "contract: {for_some: {k: {domain: int}, n: {domain: int}}, rules: {r: [$eq, k, [$abs, n]]}, accepts: {x: [[$add, k, 5]]}}",
        );
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
            panic!()
        };
        // k = -2: each case's guard is false, at the abs.
        assert_eq!(failures(i.invoke(&given(&[&[3]]))), ["rule rules.r.$eq[1]"]);
        // n is internal, named in no dim.
        assert_eq!(witness(i.invoke(&given(&[&[5]]))), ["k=0"]);
    }

    /// Each call's outcome, printed, at a level, under each strategy alone:
    /// the witness of an acceptance, a rejection's report, or `bare`.
    fn outcomes_at(
        text: &str,
        level: Level,
        calls: &[&[i64]],
    ) -> Vec<Vec<String>> {
        let case = read_case(text).unwrap();
        let resolved = resolve_case(&case).unwrap();
        let mut out = Vec::new();
        for s in [Plan::Reference, Plan::Factored, Plan::FastReject] {
            let t = ProcessTemplate::compile(
                case.contract.clone(),
                resolved.system.clone(),
                &Profile::of_level(level),
                TargetConfig::of(&[s], Select::First),
            );
            let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
                panic!()
            };
            for call in calls {
                let outcome = i.invoke_section(0, &given(&[call]));
                out.push(match outcome {
                    InvocationOutcome::Rejected(Rejection::Bare) => vec!["bare".to_string()],
                    InvocationOutcome::Accepted(_) => witness(Some(outcome)),
                    other => {
                        assert_ne!(s, Plan::FastReject, "a fast rejection reports: {other:?}");
                        report(Some(other))
                    }
                });
            }
        }
        out
    }

    /// The outcomes [`outcomes_at`] gives: the reference's and `factored`'s
    /// `outcomes`, and `fast-reject`'s, each rejection bare.
    fn under_every_strategy(outcomes: &[&[&str]]) -> Vec<Vec<String>> {
        let own: Vec<Vec<String>> = outcomes
            .iter()
            .map(|o| o.iter().map(|s| s.to_string()).collect())
            .collect();
        let fast = own
            .iter()
            .map(|o| {
                if o.iter().any(|s| s.contains('=')) && !o[0].starts_with("cases") {
                    o.clone()
                } else {
                    vec!["bare".to_string()]
                }
            })
            .collect::<Vec<_>>();
        [own.clone(), own, fast].concat()
    }

    const UNDECIDED: &str = "
contract:
  for_some: {c: {domain: int}, h: {domain: int, ge: 1}}
  accepts:
    x: [[$abs, [$add, c, 2]], [$pow, h, c], [$sub, [$mul, h, [$add, c, 4]], [$mul, 3, c]]]
";

    #[test]
    fn a_case_that_holds_beside_an_undecided_one_is_rejected() {
        // [2, 1, 12]: c = 0 or c = -4, and both {c: 0, h: 3} and
        // {c: -4, h: 1} are solutions. At L4, h is inverted from x[2], whose
        // factor c + 4 is 0 where c = -4; at L5, from x[1], whose exponent c
        // is 0 where c = 0. Each level's other case holds.
        // [3, 2, 7]: c = 1 or c = -5, and the second case is refuted: at L4
        // by x[1], at L5 by inverse.
        let want = under_every_strategy(&[&["determinacy accepts.x[0]"], &["c=1", "h=2"]]);
        for level in [Level::L4, Level::L5] {
            assert_eq!(
                outcomes_at(UNDECIDED, level, &[&[2, 1, 12], &[3, 2, 7]]),
                want,
                "{level:?}"
            );
        }
    }

    #[test]
    fn an_undecided_case_fixes_nothing_it_leaves_without_a_clean_value() {
        // w = 7: h's factor w - 7 is 0, undecided; w = 1: h = -1 fails its
        // membership. h has no clean value in the undecided case, so it may
        // take any value there, and is not inadmissible.
        let text = "contract: {for_some: {w: {domain: int, ge: 1}, h: {domain: int, ge: 1}},
                    accepts: {x: [[$abs, [$sub, w, 4]], [$mul, h, [$sub, w, 7]]]}}";
        assert_eq!(
            outcomes_at(text, Level::L4, &[&[3, 6]]),
            under_every_strategy(&[&["cases accepts.x[0]", "forced ", "inadmissible "]])
        );
    }

    #[test]
    fn a_zero_numerator_over_the_unknown_is_undecided() {
        // w = 1: h = 6 / 3 holds; w = 7: the numerator 7 - w is 0, which says
        // nothing of h.
        let text = "contract: {for_some: {w: {domain: int, ge: 1}, h: {domain: int, ge: 1}},
                    accepts: {x: [[$abs, [$sub, w, 4]], [$ratio, [$sub, 7, w], h]]}}";
        assert_eq!(
            outcomes_at(text, Level::L4, &[&[3, 3]]),
            under_every_strategy(&[&["determinacy accepts.x[0]"]])
        );
    }

    #[test]
    fn a_zero_quotient_refutes_only_where_its_numerator_is_nonzero() {
        let text = "contract: {for_some: {c: {domain: int}, h: {domain: int, ge: 1}},
                    accepts: {x: [[$abs, c], [$add, [$ratio, [$add, c, -1], h], [$mul, -1, c], 2], [$pow, h, c]]}}";
        // [1, 1, 1]: c = 1 or c = -1. Where c = 1, the numerator c - 1 and
        // the quotient are both 0, which says nothing of h; where c = -1,
        // h = 1 holds.
        for level in [Level::L4, Level::L5] {
            assert_eq!(
                outcomes_at(text, level, &[&[1, 1, 1]]),
                under_every_strategy(&[&["determinacy accepts.x[0]"]]),
                "{level:?}"
            );
        }
        // [1, 3, 1]: where c = 1, the numerator is 0, undecided; where
        // c = -1, -2/h must be 0, which refutes. No case holds, and h, with
        // no clean value in the undecided case, is not inadmissible.
        // [3, 5, 1]: where c = 3, h = 1/3 fails its membership; where
        // c = -3, -4/h must be 0, which refutes. Both are refuted, and h is
        // inadmissible.
        assert_eq!(
            outcomes_at(text, Level::L4, &[&[1, 3, 1], &[3, 5, 1]]),
            under_every_strategy(&[
                &["cases accepts.x[0]", "forced ", "inadmissible "],
                &["cases accepts.x[0]", "forced ", "inadmissible h"],
            ])
        );
    }

    #[test]
    fn a_singular_block_is_undecided() {
        // w = 7: 7a + b = 15 and a + b = 3 give a = 2, b = 1; w = 1: the
        // block is singular. With [3, 3, 3], w = 1 has many solutions.
        let text =
            "contract: {for_some: {w: {domain: int, ge: 1}, a: {domain: int}, b: {domain: int}},
                    accepts: {x: [[$abs, [$sub, w, 4]], [$add, [$mul, w, a], b], [$add, a, b]]}}";
        assert_eq!(
            outcomes_at(text, Level::L4, &[&[3, 15, 3], &[3, 3, 3]]),
            under_every_strategy(&[&["determinacy accepts.x[0]"], &["determinacy accepts.x[0]"]])
        );
    }

    #[test]
    fn an_operator_s_own_requirement_refutes_its_case() {
        // w = 7: the divisor w - 7 of $ratio is 0, which refutes; w = 1 holds.
        let divisor = "contract: {for_some: {w: {domain: int, ge: 1}, h: {domain: int, ge: 1}},
                       accepts: {x: [[$abs, [$sub, w, 4]], [$add, [$mul, h, [$ratio, 12, [$sub, w, 7]]], 20]]}}";
        assert_eq!(
            outcomes_at(divisor, Level::L4, &[&[3, 16]]),
            under_every_strategy(&[&["h=2", "w=1"]])
        );
        // w = 7: 6 / h must be 0, which refutes; w = 1 holds, with h = 1.
        let quotient = "contract: {for_some: {w: {domain: int, ge: 1}, h: {domain: int, ge: 1}},
                        accepts: {x: [[$abs, [$sub, w, 4]], [$add, [$ratio, 6, h], w]]}}";
        assert_eq!(
            outcomes_at(quotient, Level::L4, &[&[3, 7]]),
            under_every_strategy(&[&["h=1", "w=1"]])
        );
    }

    #[test]
    fn a_variable_clean_in_one_case_taken_is_forced() {
        let (t, _) = template(
            "contract: {for_some: {h: {domain: int, ge: 1}, w: {domain: int, ge: 1}}, rules: {narrow: [$lt, w, [$mul, 4, h]]},
                        accepts: {x: [h, [$abs, [$sub, w, 4]]]}}",
        );
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
            panic!()
        };
        // w = 21 fails narrow, which taints nothing; w = -13 fails its
        // membership.
        assert_eq!(
            report(i.invoke(&given(&[&[5, 17]]))),
            ["cases accepts.x[1]", "forced h=5 w=21", "inadmissible "]
        );
    }

    const PADDED: &str = "
contract:
  params: {pad: {domain: int, ge: 0}, s: {domain: int}}
  for_some: {h: {domain: int, ge: 1}}
  accepts: {x: [[$if, [$gt, pad, 0], [$add, h, pad], [$mul, s, h]]]}
instances: {}
";

    #[test]
    fn instantiate_drops_the_cases_whose_guards_over_parameters_are_false() {
        let (t, _) = template(PADDED);
        let outcome = |pad: i64, s: i64| t.instantiate(vec![Rat::from(pad), Rat::from(s)]);
        // pad = 2 drops the case that needs s != 0.
        let InstanceOutcome::Instantiated(i) = outcome(2, 0) else {
            panic!()
        };
        assert_eq!(i.live(), [0]);
        assert_eq!(witness(i.invoke(&given(&[&[5]]))), ["h=3"]);
        let InstanceOutcome::Instantiated(i) = outcome(0, 3) else {
            panic!()
        };
        assert_eq!(i.live(), [1]);
        assert_eq!(witness(i.invoke(&given(&[&[6]]))), ["h=2"]);
        // In the case kept, s = 0 fails its determinacy condition.
        assert_eq!(
            outcome(0, 0),
            InstanceOutcome::Unsolvable {
                free: vec!["h".into()]
            }
        );
    }

    #[test]
    fn a_case_whose_quotient_must_be_zero_is_dropped_and_with_every_case_the_instance_is_vacuous() {
        let (t, _) = template(
            "contract: {params: {k: {domain: rat}}, for_some: {q: {domain: rat}, n: {domain: int}},
                        rules: {r: [$eq, [$if, [$gt, n, 0], [$ratio, 6, q], [$add, q, 1]], k]}, accepts: {x: [n]}}
instances: {}",
        );
        // k = 0: where n > 0, 6/q must be 0, so that case holds for no input.
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![Rat::zero()]) else {
            panic!()
        };
        assert_eq!(i.live(), [1]);
        // The case kept is not taken, and reports its false guard.
        assert_eq!(failures(i.invoke(&given(&[&[2]]))), ["rule rules.r.$eq[0]"]);
        // Where k < 0 is false at instantiate, the other case is dropped too.
        let (t, _) = template(
            "contract: {params: {k: {domain: rat}}, for_some: {q: {domain: rat}, n: {domain: int}},
                        rules: {r: [$eq, [$if, [$ge, k, 0], [$ratio, 6, q], [$add, q, 1]], k]}, accepts: {x: [n]}}
instances: {}",
        );
        assert!(matches!(
            t.instantiate(vec![Rat::zero()]),
            InstanceOutcome::Refused(Refusal::Vacuous { .. })
        ));
    }

    const BOUNDARY: &str = "
contract:
  for_some: {b: {domain: int, ge: 2}, c: {domain: int, mod: 2}}
  accepts: {x: [b, c, [$add, b, 1]]}
  yields: {y: [[$sub, b, 1]]}
";

    #[test]
    fn rejections_report_the_boundary() {
        let (t, _) = template(BOUNDARY);
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
            panic!()
        };
        assert_eq!(
            failures(i.invoke(&given(&[&[1, 3, 5]]))),
            ["membership for_some.b 1", "membership for_some.c 3"]
        );
        assert_eq!(
            failures(i.invoke(&given(&[&[2, 4, 5]]))),
            ["equality accepts.x[2] 3"]
        );
        assert_eq!(
            failures(i.invoke(&given(&[&[0, 4, 5]]))),
            ["membership accepts.x[0] 0"]
        );
        match i.invoke(&given(&[&[2, 4, 3]])) {
            Some(InvocationOutcome::Accepted(s)) => {
                assert_eq!(
                    s.witness,
                    [
                        ("b".to_string(), Rat::from(2)),
                        ("c".to_string(), Rat::from(4))
                    ]
                );
                assert_eq!(s.shapes[1], ("y".to_string(), vec![Rat::from(1)]));
            }
            other => panic!("{other:?}"),
        }
        assert_eq!(i.try_invoke(&given(&[&[2, 4]])), Err(GivenMismatch));
    }

    #[test]
    fn instantiate_checks_in_the_spec_order() {
        let (t, _) = template(
            "
contract:
  params: {tile: {domain: int, ge: 1}, pad: {domain: int, ge: 0}, k: {domain: int}}
  for_some: {h: {domain: rat}}
  rules: {fits: [$eq, tile, [$mul, 4, [$add, pad, 1]]]}
  requires: {whole: {term: [$ratio, tile, 8], domain: int}}
  accepts: {a: [h, [$ratio, h, k]]}
instances: {i: {tile: 8, pad: 1, k: 2}}
",
        );
        let r = |vals: [i64; 3]| match t.instantiate(vals.iter().map(|v| Rat::from(*v)).collect()) {
            InstanceOutcome::Instantiated(_) => "instantiated".to_string(),
            InstanceOutcome::Refused(r) => r.to_string(),
            other => format!("{other:?}"),
        };
        assert_eq!(r([8, 1, 2]), "instantiated");
        assert_eq!(r([0, -1, 2]), "-1 breaks the membership at $values.pad");
        assert_eq!(r([4, 1, 0]), "the rule rules.fits is false");
        assert_eq!(r([12, 2, 2]), "3/2 breaks the membership at requires.whole");
        assert_eq!(
            r([8, 1, 0]),
            "0 breaks the membership at accepts.a[1].$ratio[1]"
        );
    }

    #[test]
    fn no_section_beyond_profile() {
        let (t, _) = template(
            "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$mul, h, w], [$add, h, w]]}}",
        );
        assert!(t.sections().is_empty());
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
            panic!()
        };
        assert_eq!(i.invoke(&given(&[&[4, 4]])), None);
    }

    #[test]
    fn a_divisor_of_zero_at_the_call_taints_its_operator() {
        let (t, _) = template(
            "
contract:
  for_some: {a: {domain: int}, b: {domain: int}}
  let: {q: {be: [$ratio, a, b], domain: int}}
  accepts: {x: [a, b]}
  yields: {y: [q]}
",
        );
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
            panic!()
        };
        // b is 0: the divisor fails; q has no value, so neither q's membership
        // nor y[0] is reported. But x[1] fails the dims' membership first, and
        // b reads it: so only that is on the boundary.
        assert_eq!(
            failures(i.invoke(&given(&[&[4, 0]]))),
            ["membership accepts.x[1] 0"]
        );
        assert_eq!(
            failures(i.invoke(&given(&[&[4, 3]]))),
            ["membership let.q 4/3"]
        );
    }

    #[test]
    fn instantiate_refuses_a_parameter_time_term_past_the_bound() {
        let (t, _) = template(
            "
contract:
  params: {t: {domain: int, ge: 0}, u: {domain: rat}}
  for_some: {h: {domain: int, ge: 1}}
  rules: {small: [$le, [$pow, 2, t], [$pow, 2, 40]]}
  accepts:
    a: [h, [$mul, h, [$pow, 2, t]]]
    b: [[$mul, h, [$ratio, 1, u]]]
    c: [[$mul, h, [$pow, 3, t]]]
    d: [[$mul, h, [$if, [$gt, h, 1], [$pow, 5, t], 1]]]
    e: [[$mul, h, [$if, [$gt, t, 100], [$pow, 7, t], 1]]]
instances: {i: {t: 1, u: 1}}
",
        );
        let r = |tv: i64, u: i64| match t.instantiate(vec![Rat::from(tv), Rat::from(u)]) {
            InstanceOutcome::Instantiated(_) => "instantiated".to_string(),
            InstanceOutcome::Refused(r) => r.to_string(),
            other => format!("{other:?}"),
        };
        // The rule reads a value past the bound, so it is passed over, and the
        // bound is reported; it comes before b's divisor by path.
        assert_eq!(
            r(60, 0),
            "the value of accepts.a[1].$mul[1] is past the bound"
        );
        assert_eq!(
            r(34, 0),
            "0 breaks the membership at accepts.b[0].$mul[1].$ratio[1]"
        );
        assert_eq!(
            r(34, 1),
            "the value of accepts.c[0].$mul[1] is past the bound"
        );
        assert_eq!(r(45, 1), "the rule rules.small is false");
        assert_eq!(r(33, 1), "instantiated");
        // d's power is under a call-time guard, and e's under a false one.
        let (t, _) = template(
            "
contract:
  params: {t: {domain: int, ge: 0}}
  for_some: {h: {domain: int, ge: 1}}
  accepts:
    d: [h, [$mul, h, [$if, [$gt, h, 1], [$pow, 5, t], 1]]]
    e: [[$mul, h, [$if, [$gt, t, 100], [$pow, 7, t], 1]]]
instances: {i: {t: 1}}
",
        );
        assert!(matches!(
            t.instantiate(vec![Rat::from(60)]),
            InstanceOutcome::Instantiated(_)
        ));
        assert_eq!(
            t.instantiate(vec![Rat::from(101)]),
            InstanceOutcome::Refused(Refusal::Bound {
                at: Path::contract()
                    .key("accepts")
                    .key("e")
                    .index(0)
                    .step("$mul", 1)
                    .step("$if", 1)
            })
        );
    }

    #[test]
    fn invoke_fails_a_call_time_term_past_the_bound() {
        let (t, _) = template(
            "
contract:
  for_some: {w: {domain: int, ge: 1}}
  let: {sq: {be: [$mul, w, w], domain: int, le: 10}}
  accepts: {x: [w]}
  yields: {y: [[$mul, w, w], [$add, sq, 1], [$pow, 9, [$pow, 9, w]], [$if, [$gt, w, 5], [$pow, 2, 60], 1]]}
",
        );
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
            panic!()
        };
        match i.invoke(&given(&[&[1]])) {
            Some(InvocationOutcome::Accepted(s)) => {
                assert_eq!(s.shapes[1].1, [1, 2, 387420489, 1].map(Rat::from))
            }
            other => panic!("{other:?}"),
        }
        // 9^(9^2), and 9^(9^3) at once: decided from sizes.
        assert_eq!(failures(i.invoke(&given(&[&[2]]))), ["bound yields.y[2]"]);
        assert_eq!(failures(i.invoke(&given(&[&[3]]))), ["bound yields.y[2]"]);
        // A sym is past the bound at its definition's term; what reads it is
        // tainted, and its membership is not checked.
        assert_eq!(
            failures(i.invoke(&given(&[&[94906266]]))),
            [
                "bound let.sq.be",
                "bound yields.y[0]",
                // 9^w is past the bound already, so its power reads a tainted
                // value.
                "bound yields.y[2].$pow[1]",
                "bound yields.y[3].$if[1]",
            ]
        );
    }

    fn instance_outcome(
        t: &ProcessTemplate,
        values: &[i64],
    ) -> String {
        match t.instantiate(values.iter().map(|v| Rat::from(*v)).collect()) {
            InstanceOutcome::Instantiated(_) => "instantiated".to_string(),
            InstanceOutcome::Refused(Refusal::Vacuous { at }) => format!("vacuous {at}"),
            InstanceOutcome::Refused(r) => format!("refused: {r}"),
            InstanceOutcome::Unsolvable { free } => format!("unsolvable {}", free.join(" ")),
            InstanceOutcome::Invalid { problems } => format!("invalid {problems:?}"),
        }
    }

    #[test]
    fn an_instance_that_frees_only_internal_variables_is_unsolvable() {
        // u is named in no dim, so it is internal: k = 0 frees it alone.
        let (t, _) = template(
            "
contract:
  params: {k: {domain: int}}
  for_some: {h: {domain: int}, u: {domain: int}}
  rules: {r: [$eq, [$mul, k, u], h]}
  accepts: {a: [h]}
instances: {}
",
        );
        assert_eq!(instance_outcome(&t, &[2]), "instantiated");
        assert!(matches!(
            t.instantiate(vec![Rat::from(0)]),
            InstanceOutcome::Unsolvable { free } if free.is_empty()
        ));
    }

    #[test]
    fn requirements_of_inversion_are_checked_at_their_binding_time() {
        // tile, a parameter, is a determinacy condition; d, bound at the call,
        // is checked there; 3, a constant, is decided at determine.
        let (t, _) = template(
            "
contract:
  params: {tile: {domain: int}}
  for_some: {h: {domain: rat}, d: {domain: int}, s: {domain: rat}, u: {domain: rat}}
  accepts: {a: [[$mul, h, tile], d, [$mul, s, d], [$mul, u, 3]]}
  yields: {y: [1]}
instances: {}
",
        );
        assert_eq!(instance_outcome(&t, &[2]), "instantiated");
        assert_eq!(instance_outcome(&t, &[0]), "unsolvable h");
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![Rat::from(2)]) else {
            panic!()
        };
        match i.invoke(&given(&[&[6, 2, 5, 6]])) {
            Some(InvocationOutcome::Accepted(s)) => assert_eq!(
                s.witness,
                [
                    ("d".to_string(), Rat::from(2)),
                    ("h".to_string(), Rat::from(3)),
                    ("s".to_string(), "5/2".parse().unwrap()),
                    ("u".to_string(), Rat::from(2)),
                ]
            ),
            other => panic!("{other:?}"),
        }
        // A given d of 0 fails the dims' membership, so the factor's failure
        // reads a tainted value: only the given is reported.
        assert_eq!(
            failures(i.invoke(&given(&[&[6, 0, 5, 6]]))),
            ["membership accepts.a[1] 0"]
        );
    }

    #[test]
    fn a_zero_at_the_call_fails_at_the_operand_and_taints_the_unknown() {
        let (t, _) = template(
            "
contract:
  for_some: {d: {domain: int}, n: {domain: int}, s: {domain: rat}, q: {domain: rat}, w: {domain: rat}}
  rules: {zero: [$eq, d, [$sub, n, 1]], quot: [$eq, [$ratio, n, q], [$sub, n, 1]], over: [$eq, [$ratio, w, d], 2]}
  accepts: {a: [n, [$mul, s, d]]}
  yields: {y: [[$add, s, 1], [$mul, q, 2], [$add, w, 1]]}
",
        );
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
            panic!()
        };
        // n = 1: d = 0, the other factor of s and the divisor of w; and the
        // quotient [$ratio, n, q] must be 0. Each taints its unknown, so the
        // yields aren't checked.
        assert_eq!(
            failures(i.invoke(&given(&[&[1, 6]]))),
            [
                "membership accepts.a[1].$mul[1] 0",
                "membership rules.over.$eq[0].$ratio[1] 0",
                "membership rules.quot.$eq[0] 0",
            ]
        );
        match i.invoke(&given(&[&[3, 6]])) {
            Some(InvocationOutcome::Accepted(s)) => {
                assert_eq!(s.shapes[1].1, [Rat::from(4), Rat::from(3), Rat::from(5)])
            }
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn the_way_stops_at_the_first_step_that_fails() {
        // u is in a divisor under a product: with d = 0 the product's step
        // fails, and the quotient below it is never reached.
        let (t, _) = template(
            "
contract:
  for_some: {d: {domain: int}, u: {domain: rat}}
  accepts: {a: [d, [$add, [$mul, d, [$ratio, 6, u]], 1]]}
",
        );
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
            panic!()
        };
        // d is 0 only through a given of 0, which is tainted; d = 1 and a
        // given of 1 make the quotient 0.
        assert_eq!(
            failures(i.invoke(&given(&[&[1, 1]]))),
            ["membership accepts.a[1].$add[0].$mul[1] 0"]
        );
        let (t, _) = template(
            "
contract:
  for_some: {n: {domain: int}, u: {domain: rat}}
  rules: {r: [$eq, [$mul, [$sub, n, 1], [$ratio, 6, u]], 0]}
  accepts: {a: [n]}
",
        );
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
            panic!()
        };
        // n = 1: the factor fails; the quotient, which would be 0, is not
        // reported.
        assert_eq!(
            failures(i.invoke(&given(&[&[1]]))),
            ["membership rules.r.$eq[0].$mul[0] 0"]
        );
    }

    #[test]
    fn a_term_on_the_way_down_past_the_bound_is_a_bound_failure() {
        let (t, _) = template(
            "
contract:
  for_some: {h: {domain: rat}}
  let: {s: [$mul, 4, h]}
  accepts: {a: [[$sub, s, 9007199254740991]]}
",
        );
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
            panic!()
        };
        // s must be a₀ + (2⁵³ − 1), past the bound at its definition's term.
        assert_eq!(failures(i.invoke(&given(&[&[5]]))), ["bound let.s"]);
        // s = a₀ − (2⁵³ − 1) is bounded: accepted.
        let (t, _) = template(
            "
contract:
  for_some: {h: {domain: rat}}
  let: {s: [$mul, 4, h]}
  accepts: {a: [[$add, s, 9007199254740991]]}
",
        );
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
            panic!()
        };
        assert!(matches!(
            i.invoke(&given(&[&[5]])),
            Some(InvocationOutcome::Accepted(_))
        ));
    }

    #[test]
    fn unsolvable_instances_free_what_is_defined_from_them() {
        // h needs tile; n is defined from h by a rule, and m from n by
        // inversion; b needs nothing. n and m are marked public, so that
        // `free` lists them.
        let (t, _) = template(
            "
contract:
  params: {tile: {domain: int}, k: {domain: rat}}
  for_some: {b: {domain: int}, h: {domain: rat}, n: {domain: rat, witness: public}, m: {domain: rat, witness: public}, q: {domain: rat}}
  rules: {after: [$eq, n, [$add, h, 1]], twice: [$eq, [$mul, 2, m], n], ratio: [$eq, [$ratio, 6, q], k]}
  accepts: {a: [b, [$mul, h, tile]]}
instances: {}
",
        );
        assert_eq!(instance_outcome(&t, &[1, 1]), "instantiated");
        assert_eq!(instance_outcome(&t, &[0, 1]), "unsolvable h m n");
        // k = 0: the quotient must be 0, over 6, so no input is accepted.
        assert_eq!(instance_outcome(&t, &[1, 0]), "vacuous rules.ratio.$eq[0]");
        // The determinacy condition is checked first.
        assert_eq!(instance_outcome(&t, &[0, 0]), "unsolvable h m n");
    }

    #[test]
    fn a_zero_quotient_over_a_call_time_numerator_is_left_to_the_call() {
        // (n - 6)/h = k: with k = 0, 0/h = 0 holds for every h where n = 6,
        // so the instance is not vacuous, and each call fails at the
        // quotient: with n = 6, at the numerator too.
        let (t, _) = template(
            "
contract:
  params: {k: {domain: int}}
  for_some: {n: {domain: int}, h: {domain: rat, witness: public}}
  rules: {r: [$eq, [$ratio, [$sub, n, 6], h], k]}
  accepts: {m: [n]}
instances: {}
",
        );
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![Rat::zero()]) else {
            panic!()
        };
        assert_eq!(
            failures(i.invoke(&given(&[&[6]]))),
            [
                "membership rules.r.$eq[0] 0",
                "membership rules.r.$eq[0].$ratio[0] 0"
            ]
        );
        assert_eq!(
            failures(i.invoke(&given(&[&[7]]))),
            ["membership rules.r.$eq[0] 0"]
        );
        // A numerator known at instantiate makes it vacuous.
        let (t, _) = template(
            "
contract:
  params: {k: {domain: int}, c: {domain: int}}
  for_some: {h: {domain: rat, witness: public}}
  rules: {r: [$eq, [$ratio, c, h], k]}
  yields: {y: [1]}
instances: {}
",
        );
        assert_eq!(instance_outcome(&t, &[0, 3]), "vacuous rules.r.$eq[0]");
        assert_eq!(instance_outcome(&t, &[1, 3]), "instantiated");
    }

    #[test]
    fn a_case_whose_zero_quotient_has_a_call_time_numerator_is_kept() {
        // With u = 0, the case h > 5 needs (n - 6)/h = 0: kept, and at n = 6
        // undecided beside the case h = -1, which holds; at n = 7 refuted.
        let (t, _) = template(
            "
contract:
  params: {u: {domain: int}}
  for_some: {n: {domain: int}, h: {domain: rat, witness: public}}
  rules: {r: [$eq, [$if, [$gt, h, 5], [$ratio, [$sub, n, 6], h], [$add, h, 1]], u]}
  accepts: {m: [n]}
instances: {}
",
        );
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![Rat::zero()]) else {
            panic!()
        };
        assert_eq!(i.live(), [0, 1]);
        assert_eq!(
            failures(i.invoke(&given(&[&[6]]))),
            ["determinacy rules.r.$eq[0]"]
        );
        assert_eq!(witness(i.invoke(&given(&[&[7]]))), ["h=-1", "n=7"]);
    }

    #[test]
    fn vacuity_reports_the_first_case_in_case_order() {
        // With k = 0, w's quotient at rules.b must be 0 in every case, and
        // in the second, q's at rules.a too, which comes first in path
        // order. The first case in case order is reported, at its quotient.
        let (t, _) = template(
            "
contract:
  params: {k: {domain: int}}
  for_some: {n: {domain: int}, q: {domain: rat}, w: {domain: rat}}
  rules: {a: [$eq, [$if, [$gt, n, 0], [$add, q, w], [$ratio, 6, q]], k], b: [$eq, [$ratio, 6, w], k]}
  accepts: {x: [n]}
instances: {}
",
        );
        assert_eq!(instance_outcome(&t, &[0]), "vacuous rules.b.$eq[0]");
        assert_eq!(instance_outcome(&t, &[1]), "instantiated");
    }

    #[test]
    fn vacuity_reports_the_first_quotient_in_path_order() {
        let (t, _) = template(
            "
contract:
  params: {k: {domain: rat}}
  for_some: {p: {domain: rat}, q: {domain: rat}}
  rules: {zb: [$eq, [$ratio, 1, q], k], za: [$eq, [$add, [$ratio, 2, p], 1], [$add, k, 1]]}
  yields: {y: [1]}
instances: {}
",
        );
        assert_eq!(instance_outcome(&t, &[2]), "instantiated");
        assert_eq!(
            instance_outcome(&t, &[0]),
            "vacuous rules.za.$eq[0].$add[0]"
        );
    }

    const BLOCKS: &str = "
contract:
  params: {k: {domain: int}}
  for_some: {h: {domain: int, ge: 1}, w: {domain: int, ge: 1}, n: {domain: int}, s: {domain: rat}, t: {domain: rat}}
  rules: {sum: [$eq, n, [$add, h, w]]}
  accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w], [$add, h, w]], p: [[$add, s, [$mul, [$sub, n, 5], t]], [$sub, s, t]]}
  yields: {y: [n]}
instances: {}
";

    #[test]
    fn a_block_condition_makes_an_instance_unsolvable() {
        // blocks.yaml: where k is -1, a[0] and a[1] are singular; n is
        // defined from h and w, and s and t from n.
        let (t, _) = template(BLOCKS);
        assert_eq!(instance_outcome(&t, &[2]), "instantiated");
        assert_eq!(instance_outcome(&t, &[-1]), "unsolvable h n s t w");
        // A block whose determinant is a nonzero constant is no condition,
        // whatever k is; one over constants alone never is.
        let (t, _) = template(
            "
contract:
  params: {k: {domain: int}}
  for_some: {h: {domain: rat}, w: {domain: rat}, u: {domain: rat}, v: {domain: rat}}
  accepts: {a: [[$add, h, [$mul, k, w]], w, [$add, u, v], [$sub, u, v]]}
instances: {}
",
        );
        assert_eq!(t.template().determinacy, Some(vec![]));
        for k in [-1, 0, 1] {
            assert_eq!(instance_outcome(&t, &[k]), "instantiated");
        }
        // An inversion's condition and a block's, each freeing its own.
        let (t, _) = template(
            "
contract:
  params: {k: {domain: int}, m: {domain: int}}
  for_some: {h: {domain: rat}, w: {domain: rat}, u: {domain: rat}, z: {domain: rat, witness: public}}
  rules: {after: [$eq, z, [$add, u, 1]]}
  accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w], [$mul, u, m]]}
instances: {}
",
        );
        assert_eq!(instance_outcome(&t, &[1, 1]), "instantiated");
        assert_eq!(instance_outcome(&t, &[-1, 1]), "unsolvable h w");
        assert_eq!(instance_outcome(&t, &[1, 0]), "unsolvable u z");
        assert_eq!(instance_outcome(&t, &[-1, 0]), "unsolvable h u w z");
    }

    #[test]
    fn a_block_s_coefficient_is_checked_at_the_call() {
        // d = x₀ - 2. h's coefficient is 1 + 1/d: where d is 0 its divisor
        // fails, and where d is -1 the block is singular. Either way h has
        // no value, and w, which reads it, is not reported.
        let t = instance_of(CONTRACTS[5]);
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
            panic!()
        };
        assert_eq!(
            failures(i.invoke(&given(&[&[2, 6, 4]]))),
            ["membership accepts.x[1].$add[1].$ratio[1] 0"]
        );
        assert_eq!(
            failures(i.invoke(&given(&[&[1, 6, 4]]))),
            ["determinacy accepts.x[1]"]
        );
        // d = 1: h = 3, w = 7.
        match i.invoke(&given(&[&[3, 6, 4]])) {
            Some(InvocationOutcome::Accepted(s)) => {
                let w: Vec<String> = s.witness.iter().map(|(n, v)| format!("{n}={v}")).collect();
                assert_eq!(w, ["d=1", "h=3", "w=7"]);
            }
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn a_block_condition_is_decided_by_its_determinant() {
        // levels/l2/cancelled_call_term: [$add, k, [$sub, n, n]] is k, so the
        // determinant, -1 - k, is known at instantiate, though the coefficient
        // reads n.
        let (t, _) = template(
            "
contract:
  params: {k: {domain: int}}
  for_some: {n: {domain: int}, h: {domain: int}, w: {domain: int}}
  accepts: {m: [n], a: [[$add, h, [$mul, [$add, k, [$sub, n, n]], w]], [$sub, h, w]]}
instances: {}
",
        );
        assert_eq!(t.template().determinacy.as_ref().map(Vec::len), Some(1));
        assert_eq!(instance_outcome(&t, &[-1]), "unsolvable h w");
        assert_eq!(instance_outcome(&t, &[1]), "instantiated");
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![Rat::from(1)]) else {
            panic!()
        };
        match i.invoke(&given(&[&[3], &[5, 1]])) {
            Some(InvocationOutcome::Accepted(s)) => {
                let w: Vec<String> = s.witness.iter().map(|(n, v)| format!("{n}={v}")).collect();
                assert_eq!(w, ["h=3", "n=3", "w=2"]);
            }
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn a_block_is_solved_at_the_call() {
        let (t, _) = template(BLOCKS);
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![Rat::from(2)]) else {
            panic!()
        };
        match i.invoke(&given(&[&[6, 3, 5], &[4, 3]])) {
            Some(InvocationOutcome::Accepted(s)) => {
                let w: Vec<String> = s.witness.iter().map(|(n, v)| format!("{n}={v}")).collect();
                assert_eq!(w, ["h=4", "n=5", "s=4", "t=1", "w=1"]);
                assert_eq!(s.shapes[2].1, [Rat::from(5)]);
            }
            other => panic!("{other:?}"),
        }
        // a[2] differs from h + w; h and w aren't integers; the block of p
        // is singular where n is 4, at its first equation, with no value.
        assert_eq!(
            failures(i.invoke(&given(&[&[6, 3, 6], &[4, 3]]))),
            ["equality accepts.a[2] 5"]
        );
        assert_eq!(
            failures(i.invoke(&given(&[&[7, 3, 6], &[4, 3]]))),
            ["membership for_some.h 13/3", "membership for_some.w 4/3"]
        );
        assert_eq!(
            failures(i.invoke(&given(&[&[5, 2, 4], &[3, 2]]))),
            ["determinacy accepts.p[0]"]
        );
        // p[1]'s given fails the dims' membership, so the singular block
        // reads a tainted value: only the given is reported.
        assert_eq!(
            failures(i.invoke(&given(&[&[5, 2, 4], &[3, 0]]))),
            ["membership accepts.p[1] 0"]
        );
    }

    /// Contracts with one accepted shape `x` of three dims, and no
    /// parameters: three that L0 solves; one that needs L1, whose inversions
    /// have requirements at the call; and two that need L2: a block of two
    /// over a direct read, and a block of one whose coefficient reads a
    /// divisor at the call, singular where `d` is -1.
    const CONTRACTS: [&str; 6] = [
        BOUNDARY,
        "
contract:
  for_some: {b: {domain: int, ge: 1}, c: {domain: int, ge: 1}, n: {domain: int, ge: 1}, w: {domain: int, ge: 1}}
  let: {twice_n: [$mul, 2, n], half: {be: [$ratio, n, 2], domain: int}}
  rules: {wide: [$eq, twice_n, w], half_rule: [$eq, [$add, b, c], n], same: [$eq, w, [$mul, 2, [$add, b, c]]]}
  requires: {ordered: {term: [$sub, n, b], domain: int, ge: 0}}
  accepts: {x: [b, c, [$add, b, c]]}
  yields: {y: [n, w, [$sub, w, 3], half]}
",
        "
contract:
  for_some: {b: {domain: int}, n: {domain: int, ge: 1}, s: {domain: rat}}
  let: {r: [$ratio, n, b]}
  rules: {sr: [$eq, s, [$ratio, 1, [$sub, n, 2]]]}
  accepts: {x: [b, n, [$mul, b, 2]]}
  yields: {y: [[$add, r, 1], [$mul, s, 0]]}
",
        "
contract:
  for_some: {d: {domain: int}, s: {domain: rat}, q: {domain: rat}, n: {domain: int, ge: 1}}
  let: {t: [$mul, s, d]}
  rules: {quot: [$eq, [$ratio, n, q], [$sub, d, 1]], nr: [$eq, n, [$add, d, 1]]}
  accepts: {x: [d, [$add, t, 1], [$sub, n, d]]}
  yields: {y: [[$mul, q, 2], [$add, s, 1]]}
",
        "
contract:
  for_some: {h: {domain: int}, w: {domain: int, ge: 1}, d: {domain: int}}
  accepts: {x: [[$add, h, w, d], [$sub, h, w], d]}
  yields: {y: [[$mul, h, w], [$add, w, d]]}
",
        "
contract:
  for_some: {d: {domain: int}, h: {domain: rat}, w: {domain: rat}}
  accepts: {x: [[$add, d, 2], [$add, h, [$ratio, h, d]], [$sub, [$mul, d, w], h]]}
  yields: {y: [[$add, [$mul, 2, h], 1], [$mul, w, w]]}
",
    ];

    fn instance_of(text: &str) -> ProcessTemplate {
        template(text).0
    }

    /// A contract with two sealed nodes (`latent`): `s`, a sealed affine
    /// node, by x[1], and `tokens`, a sealed product, by the rule `fit`.
    const SEALED: &str = "
contract:
  for_some:
    b: {domain: int}
    gh: {domain: int, ge: 1, witness: internal}
    gw: {domain: int, ge: 1, witness: internal}
    p: {domain: int, ge: 1, witness: internal}
    q: {domain: int, ge: 1, witness: internal}
  let: {tokens: [$mul, gh, gw], s: [$add, [$mul, 3, p], [$mul, 5, q]]}
  rules: {fit: [$eq, tokens, [$sub, b, 3]]}
  accepts: {x: [b, s, [$add, s, b]]}
  yields: {y: [[$mul, 2, tokens], [$add, s, b]]}
";

    #[test]
    fn a_sealed_node_s_existence_is_checked_at_the_call_under_every_strategy() {
        let case = read_case(SEALED).unwrap();
        let resolved = resolve_case(&case).unwrap();
        let calls: [&[i64]; 4] = [&[9, 8, 17], &[3, 8, 11], &[9, 12, 21], &[3, 9, 12]];
        let expected: [&[&str]; 4] = [
            &["b=9"],
            // tokens is 0: what reads it is not reported.
            &["membership let.tokens 0"],
            &["membership let.s 12"],
            &["membership let.s 9", "membership let.tokens 0"],
        ];
        for s in [Plan::Reference, Plan::Factored, Plan::FastReject] {
            let t = ProcessTemplate::compile(
                case.contract.clone(),
                resolved.system.clone(),
                &implemented_profile(),
                TargetConfig::of(&[s], Select::First),
            );
            let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
                panic!()
            };
            for (call, want) in calls.iter().zip(expected) {
                let got = match i.invoke(&given(&[call])) {
                    outcome @ Some(InvocationOutcome::Accepted(_)) => witness(outcome),
                    outcome => failures(outcome),
                };
                assert_eq!(got, want, "{s:?} {call:?}");
                let bare = matches!(
                    i.invoke_section(0, &given(&[call])),
                    InvocationOutcome::Rejected(Rejection::Bare)
                );
                assert_eq!(bare, s == Plan::FastReject && want[0] != "b=9");
            }
        }
    }

    #[test]
    fn an_existence_condition_over_parameters_refuses_the_instance() {
        let (t, _) = template(
            "
contract:
  params: {n: {domain: rat, le: 100}}
  for_some:
    b: {domain: int}
    gh: {domain: int, ge: 1, witness: internal}
    gw: {domain: int, ge: 1, witness: internal}
  let: {tokens: [$mul, gh, gw]}
  rules: {fit: [$eq, tokens, n]}
  accepts: {t: [b]}
  yields: {y: [[$add, b, tokens]]}
instances: {}
",
        );
        let implied: Vec<String> = t
            .template()
            .implied
            .iter()
            .map(|i| i.at.to_string())
            .collect();
        assert_eq!(implied, ["let.tokens"]);
        assert_eq!(instance_outcome(&t, &[6]), "instantiated");
        assert_eq!(
            instance_outcome(&t, &[0]),
            "refused: 0 breaks the membership at let.tokens"
        );
        // The parameter's own membership comes first.
        assert_eq!(
            instance_outcome(&t, &[200]),
            "refused: 200 breaks the membership at $values.n"
        );
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![Rat::from(6)]) else {
            panic!()
        };
        // The witness holds no internal variable.
        let Some(InvocationOutcome::Accepted(s)) = i.invoke(&given(&[&[2]])) else {
            panic!()
        };
        assert_eq!(s.witness, [("b".to_string(), Rat::from(2))]);
        assert_eq!(s.shapes[1].1, [Rat::from(8)]);
    }

    /// An L0 contract whose values grow with its given values.
    const GROWING: &str = "
contract:
  for_some: {b: {domain: int, ge: 1}, c: {domain: int, ge: 1}, n: {domain: int}}
  let: {sq: [$mul, b, b]}
  rules: {nr: [$eq, n, [$mul, b, c]]}
  accepts: {x: [b, c, [$add, b, c]]}
  yields: {y: [n, sq, [$pow, c, 3], [$add, sq, n]]}
";

    const B: i64 = crate::rational::BOUND;

    /// A given value: small, near the square root of the bound, or near the
    /// bound itself.
    fn given_value() -> impl proptest::strategy::Strategy<Value = i64> {
        prop_oneof![-3i64..100, (1i64 << 26)..(1i64 << 27), (B - 1000)..=B,]
    }

    /// Every value a result reports: its solution's, or its failures'.
    fn reported_values(outcome: &InvocationOutcome) -> Vec<Rat> {
        match outcome {
            InvocationOutcome::Accepted(s) => s
                .witness
                .iter()
                .map(|(_, v)| v.clone())
                .chain(s.shapes.iter().flat_map(|(_, vs)| vs.iter().cloned()))
                .collect(),
            InvocationOutcome::Rejected(r) => r
                .failures()
                .unwrap_or_default()
                .iter()
                .filter_map(|f| f.value.clone())
                .collect(),
        }
    }

    /// Which stage reports a value past the bound in a contract with a term
    /// `[$mul, x, k]`, where `x` is written, a parameter, or a variable.
    fn stage_of_bound(
        x: i64,
        k: i64,
        stage: usize,
    ) -> Result<(), String> {
        let text = match stage {
            0 => format!(
                "contract: {{for_some: {{h: {{domain: int}}}}, accepts: {{a: [h]}}, yields: {{y: [\"{}\"]}}}}",
                i128::from(x) * i128::from(k)
            ),
            1 => format!(
                "contract: {{for_some: {{h: {{domain: int}}}}, accepts: {{a: [h]}}, yields: {{y: [[$mul, {x}, {k}]]}}}}"
            ),
            2 => format!(
                "contract: {{params: {{t: {{domain: int}}}}, for_some: {{}}, yields: {{y: [[$mul, t, {k}]]}}}}\ninstances: {{i: {{t: {x}}}}}"
            ),
            _ => format!(
                "contract: {{for_some: {{w: {{domain: int}}}}, accepts: {{a: [w]}}, yields: {{y: [[$mul, w, {k}]]}}}}"
            ),
        };
        let case = read_case(&text).map_err(|ps| {
            ps.iter()
                .map(|p| format!("read {} {}", p.at, p.code))
                .collect::<String>()
        })?;
        let resolved = resolve_case(&case).map_err(|ps| {
            ps.iter()
                .map(|p| format!("resolve {} {}", p.at, p.code))
                .collect::<String>()
        })?;
        let t = ProcessTemplate::compile(
            case.contract,
            resolved.system,
            &implemented_profile(),
            TargetConfig::default(),
        );
        let params = if stage == 2 {
            vec![Rat::from(x)]
        } else {
            vec![]
        };
        let i = match t.instantiate(params) {
            InstanceOutcome::Instantiated(i) => i,
            InstanceOutcome::Refused(r) => return Err(format!("instantiate {r}")),
            other => return Err(format!("instantiate {other:?}")),
        };
        if stage == 3 {
            match i.invoke(&given(&[&[x]])) {
                Some(InvocationOutcome::Accepted(_)) => {}
                outcome => return Err(format!("invoke {}", failures(outcome).join(", "))),
            }
        }
        Ok(())
    }

    /// The witness of every variable's value: the public variables', by
    /// name, sorted.
    fn public_witness(
        sys: &System,
        values: &[Rat],
    ) -> Vec<(String, Rat)> {
        let mut out: Vec<(String, Rat)> = sys
            .vars
            .iter()
            .zip(values)
            .filter(|(v, _)| v.witness == Witness::Public)
            .map(|(v, x)| (v.name.clone(), x.clone()))
            .collect();
        out.sort_by(|a, b| a.0.cmp(&b.0));
        out
    }

    /// A solve at a profile agrees with forward evaluation of the witness it
    /// gives, with the internal variables' values that the reference's
    /// definitions give: the witness is the public variables' values, every
    /// accepted dim gives back its given value, every rule holds, every
    /// membership holds, every sym and requirement is defined, and the yields
    /// are the solution's. And from the given values that a chosen witness
    /// gives, the solve gives that witness's public variables back.
    fn agrees_with_forward_evaluation(
        text: &str,
        chosen: &[i64],
        profile: &Profile,
    ) -> Result<(), TestCaseError> {
        let Ok(case) = read_case(text) else {
            return Ok(());
        };
        let Ok(resolved) = resolve_case(&case) else {
            return Ok(());
        };
        let t = ProcessTemplate::compile(
            case.contract,
            resolved.system.clone(),
            profile,
            TargetConfig::default(),
        );
        if !matches!(t.determination(), Determination::Solvable(_)) {
            return Ok(());
        }
        let params: Vec<Rat> = resolved
            .instances
            .as_ref()
            .map(|list| list[0].values.clone().unwrap())
            .unwrap_or_default();
        let InstanceOutcome::Instantiated(i) = t.instantiate(params.clone()) else {
            return Ok(());
        };
        let sys = t.system();
        for inv in &resolved.invocations {
            let outcome = i
                .invoke(&ProcessInvocation {
                    shapes: inv.shapes.clone(),
                })
                .unwrap();
            let InvocationOutcome::Accepted(s) = outcome else {
                continue;
            };
            let Determination::Solvable(reference) = t.determination() else {
                unreachable!()
            };
            let reference = reference
                .unsplit()
                .expect("the determination splits nothing");
            let mut solve = Evaluator::with_call(
                sys,
                &params,
                CallInputs {
                    givens: &inv.shapes,
                    defs: &reference.defs,
                },
            );
            let w: Vec<Rat> = (0..sys.vars.len())
                .map(|k| {
                    solve
                        .var(VarId(k))
                        .value
                        .expect("an accepted invocation's variables have values")
                })
                .collect();
            prop_assert_eq!(&s.witness, &public_witness(sys, &w), "{}", text);
            let mut ev = Evaluator::with_witness(sys, &params, &w);
            for (k, dim) in sys.accepts[0].dims.iter().enumerate() {
                prop_assert_eq!(
                    ev.term(dim.term).value,
                    Some(inv.shapes[0][k].clone()),
                    "{}",
                    text
                );
            }
            for r in &sys.rules {
                prop_assert_eq!(ev.relation(&r.relation).0, Some(true), "{}", text);
            }
            for (v, value) in sys.vars.iter().zip(&w) {
                prop_assert!(v.membership.contains(value));
            }
            for (k, dim) in sys.yields[0].dims.iter().enumerate() {
                prop_assert_eq!(ev.term(dim.term).value, Some(s.shapes[1].1[k].clone()));
            }
            for r in sys.call.iter().chain(&sys.implied) {
                let _ = ev.operand(r.operand);
            }
            prop_assert!(ev.failures().is_empty(), "{}: {:?}", text, ev.failures());
        }
        // From the given values that forward evaluation gives from a
        // chosen witness of which the rules hold, the reference
        // determination gives that witness back, whatever the dims'
        // memberships, unless an inversion's requirement fails of it, or a
        // block is singular under it, or a value on the way is past the
        // bound.
        // When every check holds of it, the solve accepts the given
        // values, with that witness.
        let w: Vec<Rat> = sys
            .vars
            .iter()
            .zip(chosen)
            .map(|(_, v)| Rat::from(*v))
            .collect();
        let mut ev = Evaluator::with_witness(sys, &params, &w);
        let Some(dims) = sys.accepts[0]
            .dims
            .iter()
            .map(|d| ev.term(d.term).value)
            .collect::<Option<Vec<Rat>>>()
        else {
            return Ok(());
        };
        let mut holds = true;
        for r in &sys.rules {
            holds &= ev.relation(&r.relation).0 == Some(true);
        }
        if !holds || !ev.failures().is_empty() {
            return Ok(());
        }
        // From L5 a variable's membership picks its even root, so a witness
        // outside it may not be the one given back.
        if profile.level() >= Level::L5
            && !sys
                .vars
                .iter()
                .zip(&w)
                .all(|(v, x)| v.membership.contains(x))
        {
            return Ok(());
        }
        let Determination::Solvable(reference) = t.determination() else {
            unreachable!()
        };
        let reference = reference
            .unsplit()
            .expect("the determination splits nothing");
        let givens = vec![dims.clone()];
        let mut solve = Evaluator::with_call(
            sys,
            &params,
            CallInputs {
                givens: &givens,
                defs: &reference.defs,
            },
        );
        for (k, x) in w.iter().enumerate() {
            match solve.var(VarId(k)).value {
                Some(got) => prop_assert_eq!(&got, x, "{}", text),
                None => prop_assert!(
                    solve.failures().iter().any(|f| {
                        f.value.as_ref().is_some_and(Rat::is_zero)
                            || matches!(f.check, Check::Bound | Check::Determinacy)
                    }),
                    "{}",
                    text
                ),
            }
        }
        // An inversion's requirement, or a block's, that fails of the witness
        // leaves its unknowns undetermined by the given values, so the solve
        // rejects them, though every check holds of the witness.
        if !solve.failures().is_empty() {
            return Ok(());
        }
        holds &= dims.iter().all(|d| Membership::int_ge_1().contains(d))
            && sys
                .vars
                .iter()
                .zip(&w)
                .all(|(v, x)| v.membership.contains(x));
        for d in &sys.yields[0].dims {
            holds &= ev
                .term(d.term)
                .value
                .is_some_and(|y| Membership::int_ge_1().contains(&y));
        }
        for k in 0..sys.syms.len() {
            holds &= ev.sym(SymId(k)).value.is_some();
        }
        for r in &sys.call {
            holds &= ev
                .operand(r.operand)
                .value
                .is_some_and(|q| r.membership.contains(&q));
        }
        if !holds || !ev.failures().is_empty() {
            return Ok(());
        }
        match i.invoke(&ProcessInvocation { shapes: givens }).unwrap() {
            InvocationOutcome::Accepted(s) => {
                prop_assert_eq!(s.witness, public_witness(sys, &w), "{}", text);
            }
            InvocationOutcome::Rejected(fs) => prop_assert!(false, "{}: {:?}", text, fs),
        }
        Ok(())
    }

    /// What [`piecewise_agrees_with_forward_evaluation`] finds of a call:
    /// every check holds of its witness, forward evaluated.
    fn every_check_holds(
        sys: &System,
        ev: &mut Evaluator<'_>,
        w: &[Rat],
        dims: &[Rat],
    ) -> bool {
        let mut holds = dims.iter().all(|d| Membership::int_ge_1().contains(d))
            && sys
                .vars
                .iter()
                .zip(w)
                .all(|(v, x)| v.membership.contains(x));
        for r in &sys.rules {
            holds &= ev.relation(&r.relation).0 == Some(true);
        }
        for d in &sys.yields[0].dims {
            holds &= ev
                .term(d.term)
                .value
                .is_some_and(|y| Membership::int_ge_1().contains(&y));
        }
        holds && ev.failures().is_empty()
    }

    /// A solve at L4 agrees with forward evaluation of the contract as
    /// written: at every call it accepts, the witness gives back every
    /// given dim and the yields, and every check holds of it; and from the
    /// given values that a chosen witness gives, when every check holds of
    /// it, the case whose pieces are the ones forward evaluation takes holds,
    /// so the solve gives that witness back, or is rejected as ambiguous,
    /// with one `determinacy` failure at a piecewise term.
    fn piecewise_agrees_with_forward_evaluation(
        text: &str,
        chosen: &[i64],
    ) -> Result<(), TestCaseError> {
        let Ok(case) = read_case(text) else {
            return Ok(());
        };
        let Ok(resolved) = resolve_case(&case) else {
            return Ok(());
        };
        let t = ProcessTemplate::compile(
            case.contract,
            resolved.system.clone(),
            &Profile::of_level(Level::L4),
            TargetConfig::default(),
        );
        if !matches!(t.determination(), Determination::Solvable(_)) {
            return Ok(());
        }
        let params = resolved.instances.as_ref().unwrap()[0]
            .values
            .clone()
            .unwrap();
        let InstanceOutcome::Instantiated(i) = t.instantiate(params.clone()) else {
            return Ok(());
        };
        let sys = t.system();
        prop_assert!(sys.vars.iter().all(|v| v.witness == Witness::Public));
        for inv in &resolved.invocations {
            let call = ProcessInvocation {
                shapes: inv.shapes.clone(),
            };
            let Some(InvocationOutcome::Accepted(s)) = i.invoke(&call) else {
                continue;
            };
            // Every variable is public, so the witness, by variable.
            let w: Vec<Rat> = sys
                .vars
                .iter()
                .map(|v| {
                    s.witness
                        .iter()
                        .find(|(n, _)| *n == v.name)
                        .map(|(_, x)| x.clone())
                        .expect("a witness holds every public variable")
                })
                .collect();
            let mut ev = Evaluator::with_witness(sys, &params, &w);
            for (k, dim) in sys.accepts[0].dims.iter().enumerate() {
                prop_assert_eq!(
                    ev.term(dim.term).value,
                    Some(inv.shapes[0][k].clone()),
                    "{}",
                    text
                );
            }
            for (k, dim) in sys.yields[0].dims.iter().enumerate() {
                prop_assert_eq!(
                    ev.term(dim.term).value,
                    Some(s.shapes[1].1[k].clone()),
                    "{}",
                    text
                );
            }
            prop_assert!(
                every_check_holds(sys, &mut ev, &w, &inv.shapes[0]),
                "{}",
                text
            );
        }
        let w: Vec<Rat> = chosen.iter().map(|v| Rat::from(*v)).collect();
        let mut ev = Evaluator::with_witness(sys, &params, &w);
        let Some(dims) = sys.accepts[0]
            .dims
            .iter()
            .map(|d| ev.term(d.term).value)
            .collect::<Option<Vec<Rat>>>()
        else {
            return Ok(());
        };
        if !every_check_holds(sys, &mut ev, &w, &dims) {
            return Ok(());
        }
        match i.invoke(&ProcessInvocation { shapes: vec![dims] }).unwrap() {
            InvocationOutcome::Accepted(s) => {
                prop_assert_eq!(s.witness, public_witness(sys, &w), "{}", text);
            }
            InvocationOutcome::Rejected(Rejection::Reported(fs)) => {
                prop_assert_eq!(fs.len(), 1, "{}", text);
                prop_assert_eq!(fs[0].check, Check::Determinacy, "{}", text);
                prop_assert!(fs[0].at.to_string().starts_with("accepts.x["), "{}", text);
            }
            other => prop_assert!(false, "{}: {:?}", text, other),
        }
        Ok(())
    }

    /// At every call that a case's instance accepts, its own invocations and
    /// the one forward evaluation gives from a chosen witness, each division's
    /// parts, as the solve gives them, recompose its dividend, and are in
    /// range.
    fn divisions_recompose(
        text: &str,
        chosen: &[i64],
    ) -> Result<(), TestCaseError> {
        let Ok(case) = read_case(text) else {
            return Ok(());
        };
        let Ok(resolved) = resolve_case(&case) else {
            return Ok(());
        };
        let t = ProcessTemplate::compile(
            case.contract,
            resolved.system.clone(),
            &Profile::of_level(Level::L3),
            TargetConfig::default(),
        );
        let Determination::Solvable(reference) = t.determination() else {
            return Ok(());
        };
        let reference = reference
            .unsplit()
            .expect("the determination splits nothing");
        let params = resolved.instances.as_ref().unwrap()[0]
            .values
            .clone()
            .unwrap();
        let InstanceOutcome::Instantiated(i) = t.instantiate(params.clone()) else {
            return Ok(());
        };
        let sys = t.system();
        let mut calls: Vec<Vec<Vec<Rat>>> = resolved
            .invocations
            .iter()
            .map(|inv| inv.shapes.clone())
            .collect();
        let w: Vec<Rat> = chosen.iter().map(|v| Rat::from(*v)).collect();
        let mut ev = Evaluator::with_witness(sys, &params, &w);
        if let Some(dims) = sys.accepts[0]
            .dims
            .iter()
            .map(|d| ev.term(d.term).value)
            .collect::<Option<Vec<Rat>>>()
        {
            calls.push(vec![dims]);
        }
        for givens in calls {
            let call = ProcessInvocation {
                shapes: givens.clone(),
            };
            if !matches!(i.invoke(&call), Some(InvocationOutcome::Accepted(_))) {
                continue;
            }
            let mut solve = Evaluator::with_call(
                sys,
                &params,
                CallInputs {
                    givens: &givens,
                    defs: &reference.defs,
                },
            );
            for k in 0..sys.vars.len() {
                let _ = solve.var(VarId(k));
            }
            for d in 0..sys.divisions.len() {
                let d = DivId(d);
                let e = solve.dividend(d).value;
                let k = solve.part(d, Part::Quotient).value;
                let m = solve.part(d, Part::Remainder).value;
                let c = match sys.divisions[d.0].divisor {
                    Some(c) => solve.term(c).value,
                    None => Some(Rat::one()),
                };
                let (Some(e), Some(c), Some(k), Some(m)) = (e, c, k, m) else {
                    continue;
                };
                prop_assert!(k.is_integer(), "{}: {}", text, k);
                prop_assert!(!m.is_negative() && m < c, "{}: {} by {}", text, m, c);
                prop_assert_eq!(c * k + m, e, "{}", text);
            }
            prop_assert!(
                solve.failures().is_empty(),
                "{}: {:?}",
                text,
                solve.failures()
            );
        }
        Ok(())
    }

    /// A contract with three parameters, for the laws over given values.
    const GIVEN: &str = "
contract:
  params: {k: {domain: int}, s: {domain: rat}, tile: {domain: int_ge_1}}
  for_some: {h: {domain: int}}
  accepts: {a: [[$mul, h, tile], [$add, h, k]]}
  yields: {y: [[$mul, s, h]]}
";

    /// Given values, as a case writes them and as a caller gives them. The
    /// generators are in a module of their own, where proptest's `Strategy`
    /// is the one in scope.
    mod given {
        use proptest::prelude::*;

        use crate::{
            process::GivenValue,
            rational::Rat,
        };

        /// One given value, as a case writes it and as a caller gives it.
        #[derive(Clone, Debug)]
        pub(super) enum Written {
            Int(i64),
            Ratio(i64, i64),
            Word,
            Huge,
        }

        impl Written {
            pub(super) fn yaml(&self) -> String {
                match self {
                    Written::Int(i) => i.to_string(),
                    Written::Ratio(n, d) => format!("\"{n}/{d}\""),
                    Written::Word => "two".into(),
                    Written::Huge => "\"9007199254740992\"".into(),
                }
            }

            pub(super) fn given(&self) -> GivenValue {
                match self {
                    Written::Int(i) => GivenValue::Number(Rat::from(*i)),
                    Written::Ratio(n, d) => GivenValue::Text(format!("{n}/{d}")),
                    Written::Word => GivenValue::Text("two".into()),
                    Written::Huge => GivenValue::Number("9007199254740992".parse().unwrap()),
                }
            }
        }

        pub(super) fn written() -> impl Strategy<Value = Written> {
            prop_oneof![
                6 => (-3i64..6).prop_map(Written::Int),
                2 => (-5i64..6, 1i64..4).prop_map(|(n, d)| Written::Ratio(n, d)),
                1 => Just(Written::Word),
                1 => Just(Written::Huge),
            ]
        }

        /// Named given values: each of the parameters, or a name that is not
        /// one, present or not, in any order.
        pub(super) fn given_values() -> impl Strategy<Value = Vec<(&'static str, Written)>> {
            let names = ["k", "s", "tile", "tlie"];
            (
                proptest::collection::vec((any::<bool>(), written()), 4),
                Just(names.to_vec()).prop_shuffle(),
                0usize..4,
            )
                .prop_map(move |(each, order, extra)| {
                    order
                        .into_iter()
                        .zip(each)
                        .filter(|(n, (keep, _))| *keep && (*n != "tlie" || extra == 0))
                        .map(|(n, (_, w))| (n, w))
                        .collect()
                })
        }
    }

    use given::given_values;

    fn outcome_printed(o: &InstanceOutcome<'_>) -> String {
        match o {
            InstanceOutcome::Instantiated(i) => format!("instantiated {:?}", i.params()),
            InstanceOutcome::Invalid { problems } => {
                let ps: Vec<String> = problems
                    .iter()
                    .map(|p| format!("{} {}", p.at, p.code))
                    .collect();
                format!("invalid {ps:?}")
            }
            InstanceOutcome::Refused(r) => format!("refused {r:?}"),
            InstanceOutcome::Unsolvable { free } => format!("unsolvable {free:?}"),
        }
    }

    #[test]
    fn given_values_are_checked_before_the_parameter_domain() {
        let (t, _) = template(&format!("{GIVEN}instances: {{}}"));
        let r = |given: Vec<(&str, GivenValue)>| {
            outcome_printed(&t.instantiate_given(&GivenParams::of(given)))
        };
        let n = |i: i64| GivenValue::Number(Rat::from(i));
        assert_eq!(
            r(vec![
                ("tile", n(4)),
                ("s", GivenValue::Text("1/2".into())),
                ("k", n(2))
            ]),
            format!(
                "instantiated {:?}",
                [Rat::from(2), "1/2".parse::<Rat>().unwrap(), Rat::from(4)]
            )
        );
        assert_eq!(
            r(vec![("k", n(2)), ("s", n(1)), ("tile", n(0))]),
            format!(
                "refused {:?}",
                Refusal::Membership {
                    at: Path::value("tile"),
                    value: Rat::from(0)
                }
            )
        );
        assert_eq!(
            r(vec![("k", GivenValue::Text("2.5".into())), ("s", n(1))]),
            "invalid [\"$values.k not_a_number\"]"
        );
        assert_eq!(
            r(vec![("k", n(2)), ("tile", n(4))]),
            "invalid [\"$values given_mismatch\"]"
        );
        assert_eq!(
            r(vec![("k", n(2)), ("s", n(1)), ("tile", n(4)), ("j", n(1))]),
            "invalid [\"$values.j given_mismatch\"]"
        );
        // A value past the bound is invalid through either door.
        let huge: Rat = "-9007199254740992".parse().unwrap();
        assert_eq!(
            outcome_printed(&t.instantiate(vec![Rat::from(2), huge.clone(), Rat::from(4)])),
            "invalid [\"$values.s bound\"]"
        );
        assert_eq!(
            r(vec![
                ("k", n(2)),
                ("s", GivenValue::Number(huge)),
                ("tile", n(4))
            ]),
            "invalid [\"$values.s bound\"]"
        );
    }

    proptest! {
        /// An instance's values give the same outcome, problems and all, as a
        /// case's instance, read and resolved, and as a caller's
        /// [`GivenParams`] at the instance's path; and a caller's values in
        /// the parameter domain, by name in any order, give the outcome of
        /// the same values by parameter.
        #[test]
        fn a_case_s_instance_and_a_caller_s_values_agree(given in given_values()) {
            let entries: Vec<String> = given.iter().map(|(n, w)| format!("{n}: {}", w.yaml())).collect();
            let text = format!("{GIVEN}instances: {{i: {{{}}}}}\n", entries.join(", "));
            let (t, resolved) = template(&text);
            let instance = &resolved.instances.as_ref().unwrap()[0];
            let from_case = match &instance.values {
                Ok(values) => t.instantiate(values.clone()),
                Err(problems) => InstanceOutcome::Invalid { problems: problems.clone() },
            };
            let at = Path::case().key("instances").key("i");
            let caller = GivenParams {
                values: given.iter().map(|(n, w)| (n.to_string(), at.key(n), w.given())).collect(),
                at,
            };
            prop_assert_eq!(outcome_printed(&from_case), outcome_printed(&t.instantiate_given(&caller)), "{}", text);
            if let Ok(values) = &instance.values {
                let at_values = GivenParams::of(given.iter().map(|(n, w)| (*n, w.given())));
                prop_assert_eq!(
                    outcome_printed(&t.instantiate_given(&at_values)),
                    outcome_printed(&t.instantiate(values.clone()))
                );
            }
        }

        /// A solve agrees with forward evaluation of its witness: every accepted dim gives back its given value,
        /// every rule holds, every membership holds, and the yields are the solution's.
        #[test]
        fn a_solve_agrees_with_forward_evaluation_of_its_witness(
            which in 0..CONTRACTS.len(),
            x in prop::collection::vec(-3i64..12, 3),
        ) {
            let t = instance_of(CONTRACTS[which]);
            let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else { panic!() };
            let outcome = i.invoke(&given(&[&x])).unwrap();
            let sys = t.system();
            match outcome {
                InvocationOutcome::Accepted(s) => {
                    let w: Vec<Rat> = sys.vars.iter().map(|v| {
                        s.witness.iter().find(|(n, _)| *n == v.name).unwrap().1.clone()
                    }).collect();
                    let mut ev = Evaluator::with_witness(sys, &[], &w);
                    for (k, dim) in sys.accepts[0].dims.iter().enumerate() {
                        prop_assert_eq!(ev.term(dim.term).value, Some(Rat::from(x[k])));
                    }
                    for r in &sys.rules {
                        prop_assert_eq!(ev.relation(&r.relation).0, Some(true));
                    }
                    for (v, value) in sys.vars.iter().zip(&w) {
                        prop_assert!(v.membership.contains(value));
                    }
                    for (k, dim) in sys.yields[0].dims.iter().enumerate() {
                        prop_assert_eq!(ev.term(dim.term).value, Some(s.shapes[1].1[k].clone()));
                    }
                    for k in 0..sys.syms.len() {
                        let _ = ev.sym(SymId(k));
                    }
                    prop_assert!(ev.failures().is_empty());
                }
                InvocationOutcome::Rejected(r) => prop_assert!(r.failures().is_some_and(|fs| !fs.is_empty())),
            }
        }

        /// A solve at L1 agrees with forward evaluation of the witness it
        /// gives, and gives back a chosen witness.
        #[test]
        fn an_l1_solve_agrees_with_forward_evaluation_of_its_witness(
            text in crate::testing::case(),
            chosen in prop::collection::vec(prop_oneof![3 => 1i64..7, 1 => -2i64..1], 4),
        ) {
            agrees_with_forward_evaluation(&text, &chosen, &Profile::of_level(Level::L1))?;
        }

        /// A solve at L2 agrees with forward evaluation of the witness it
        /// gives, and gives back a chosen witness, over contracts with blocks.
        #[test]
        fn an_l2_solve_agrees_with_forward_evaluation_of_its_witness(
            text in prop_oneof![crate::testing::case(), crate::testing::blocks()],
            chosen in prop::collection::vec(prop_oneof![3 => 1i64..7, 1 => -2i64..1], 4),
        ) {
            agrees_with_forward_evaluation(&text, &chosen, &Profile::of_level(Level::L2))?;
        }

        /// A solve at L3 agrees with forward evaluation of the witness it
        /// gives, and gives back a chosen witness, over contracts with
        /// divisions, and the contracts of L2's laws.
        #[test]
        fn an_l3_solve_agrees_with_forward_evaluation_of_its_witness(
            text in prop_oneof![crate::testing::case(), crate::testing::blocks(), crate::testing::quasi()],
            chosen in prop::collection::vec(prop_oneof![3 => 1i64..40, 1 => -2i64..1], 4),
        ) {
            agrees_with_forward_evaluation(&text, &chosen, &Profile::of_level(Level::L3))?;
        }

        /// A solve at L5 agrees with forward evaluation of the witness it
        /// gives: an exact root or log round-trips, so that forward evaluation
        /// of the value it solves gives the value observed; and from the given
        /// values that a chosen witness of the variables' memberships gives,
        /// the solve gives that witness back.
        #[test]
        fn an_l5_solve_agrees_with_forward_evaluation_of_its_witness(
            text in crate::testing::powers(),
            chosen in prop::collection::vec(prop_oneof![3 => 1i64..5, 1 => -3i64..1], 3),
        ) {
            agrees_with_forward_evaluation(&text, &chosen, &Profile::of_level(Level::L5))?;
        }

        /// A solve at L4 agrees with forward evaluation of the witness it
        /// gives, in the case that holds; and from the given values that a
        /// chosen witness gives, when every check holds of it, the solve
        /// gives that witness back, or finds a second case that holds or is
        /// undecided.
        #[test]
        fn an_l4_solve_agrees_with_forward_evaluation_of_its_witness(
            text in crate::testing::piecewise(),
            chosen in prop::collection::vec(prop_oneof![3 => 0i64..9, 1 => -3i64..0], 3),
        ) {
            piecewise_agrees_with_forward_evaluation(&text, &chosen)?;
        }

        /// A division's quotient and remainder recompose its dividend, with
        /// the quotient an integer and the remainder in `[0, c)`, however the
        /// solve bound them: with the dividend, by inversion, by the defining
        /// equation, or in a block; at every call it accepts.
        #[test]
        fn a_division_s_parts_recompose_its_dividend(
            text in crate::testing::quasi(),
            chosen in prop::collection::vec(prop_oneof![3 => 0i64..40, 1 => -3i64..0], 3),
        ) {
            divisions_recompose(&text, &chosen)?;
        }

        /// Inversion gives back a witness: L1 solves every triangular
        /// contract, and from the given values forward evaluation gives from
        /// a witness of which the rules hold, its solve gives that witness,
        /// unless a requirement of an inversion fails of it at the call.
        #[test]
        fn inversion_gives_back_the_witness(
            text in crate::testing::triangular(),
            chosen in prop::collection::vec(prop_oneof![-6i64..0, 1i64..7], 4),
            denominators in prop::collection::vec(1i64..4, 4),
        ) {
            let case = read_case(&text).unwrap();
            let resolved = resolve_case(&case).unwrap();
            let t = ProcessTemplate::compile(
                case.contract,
                resolved.system.clone(),
                &implemented_profile(),
                TargetConfig::default(),
            );
            let Determination::Solvable(reference) = t.determination() else {
                return Err(TestCaseError::fail(format!("not solvable: {text}")));
            };
            let reference = reference.unsplit().expect("the determination splits nothing");
            let params = resolved.instances.as_ref().unwrap()[0].values.clone().unwrap();
            let InstanceOutcome::Instantiated(_) = t.instantiate(params.clone()) else {
                prop_assert!(params[0].is_zero(), "{}", text);
                return Ok(());
            };
            let sys = t.system();
            let w: Vec<Rat> = chosen
                .iter()
                .zip(&denominators)
                .map(|(n, d)| Rat::from(*n).checked_div(&Rat::from(*d)).unwrap())
                .collect();
            let mut ev = Evaluator::with_witness(sys, &params, &w);
            let Some(dims) = sys.accepts[0]
                .dims
                .iter()
                .map(|d| ev.term(d.term).value)
                .collect::<Option<Vec<Rat>>>()
            else {
                return Ok(());
            };
            for r in &sys.rules {
                if ev.relation(&r.relation).0 != Some(true) {
                    return Ok(());
                }
            }
            let givens = vec![dims];
            let mut solve = Evaluator::with_call(sys, &params, CallInputs { givens: &givens, defs: &reference.defs });
            for (k, x) in w.iter().enumerate() {
                match solve.var(VarId(k)).value {
                    Some(got) => prop_assert_eq!(&got, x, "{}", text),
                    None => prop_assert!(
                        solve.failures().iter().any(|f| f.value.as_ref().is_some_and(Rat::is_zero)),
                        "{}", text
                    ),
                }
            }
        }

        /// Every value a solve reports is bounded, whatever the given values.
        #[test]
        fn every_value_a_solve_reports_is_bounded(
            which in 0..=CONTRACTS.len(),
            x in prop::collection::vec(given_value(), 3),
        ) {
            let text = CONTRACTS.get(which).copied().unwrap_or(GROWING);
            let t = instance_of(text);
            let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else { panic!() };
            let outcome = i.invoke(&given(&[&x])).unwrap();
            for v in reported_values(&outcome) {
                prop_assert!(v.is_bounded(), "{v}");
            }
        }

        /// Values well inside the bound solve as they do in exact arithmetic,
        /// with no `bound` failure.
        #[test]
        fn values_well_inside_the_bound_solve_as_before(
            b in 1i64..2000,
            c in 1i64..2000,
            which in 0..CONTRACTS.len(),
            x in prop::collection::vec(-3i64..12, 3),
        ) {
            let t = instance_of(GROWING);
            let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else { panic!() };
            let Some(InvocationOutcome::Accepted(s)) = i.invoke(&given(&[&[b, c, b + c]])) else {
                panic!("not accepted")
            };
            let y: Vec<Rat> = [b * c, b * b, c * c * c, b * b + b * c].into_iter().map(Rat::from).collect();
            prop_assert_eq!(&s.shapes[1].1, &y);

            let t = instance_of(CONTRACTS[which]);
            let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else { panic!() };
            if let InvocationOutcome::Rejected(Rejection::Reported(fs)) = i.invoke(&given(&[&x])).unwrap() {
                prop_assert!(fs.iter().all(|f| f.check != Check::Bound));
            }
        }

        /// One value pushed past the bound gives `bound` at the stage that
        /// computes it: read for a written number, resolve for a constant,
        /// instantiate for a parameter's, invoke for a variable's. Just inside
        /// the bound, every stage passes.
        #[test]
        fn one_value_past_the_bound_gives_bound_at_its_stage(
            k in 2i64..5000,
            above in 0i64..1000,
            stage in 0usize..4,
        ) {
            let inside = B / k;
            let past = (inside + 1 + above).min(B);
            prop_assert_eq!(stage_of_bound(inside, k, stage), Ok(()));
            let expected = match stage {
                0 => "read yields.y[0] bound".to_string(),
                1 => "resolve yields.y[0] bound".to_string(),
                2 => "instantiate the value of yields.y[0] is past the bound".to_string(),
                _ => "invoke bound yields.y[0]".to_string(),
            };
            prop_assert_eq!(stage_of_bound(past, k, stage), Err(expected));
        }

        /// The reference report doesn't depend on the order the schedule's steps run in.
        #[test]
        fn the_report_does_not_depend_on_the_schedule(
            which in 0..=CONTRACTS.len(),
            x in prop::collection::vec(-3i64..12, 3),
            seed in any::<u64>(),
        ) {
            let t = instance_of(CONTRACTS.get(which).copied().unwrap_or(SEALED));
            let section = &t.sections()[0];
            let Determination::Solvable(solved) = t.determination() else {
                unreachable!("a template with a section is solvable")
            };
            let live: Vec<usize> = (0..solved.cases.len()).collect();
            let givens = vec![x.iter().map(|v| Rat::from(*v)).collect::<Vec<_>>()];
            let none = vec![BTreeMap::new(); section.plans.len()];
            let in_order = run(solved, &live, &[], &section.plans, &none, false, &givens);
            let mut shuffled = section.plans.clone();
            // A deterministic shuffle from the seed.
            let mut state = seed | 1;
            for plan in &mut shuffled {
                let n = plan.schedule.steps.len();
                for k in (1..n).rev() {
                    state ^= state << 13;
                    state ^= state >> 7;
                    state ^= state << 17;
                    plan.schedule.steps.swap(k, (state % (k as u64 + 1)) as usize);
                }
            }
            prop_assert_eq!(run(solved, &live, &[], &shuffled, &none, false, &givens), in_order);
        }
    }
}
