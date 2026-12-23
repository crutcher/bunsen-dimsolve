//! The caller's operations: compile, instantiate and invoke.
//!
//! A [`ProcessTemplate`] is a compiled contract (`spec/stages.md`, The caller's
//! operations): its shared part (the source, the names and the system, the
//! [`Signature`], the [`CompleteTemplate`] with prune's marks) and its strategy
//! sections. A [`ProcessInstance`] is a template with parameter values, checked
//! against the parameter domain. Invoking an instance with a
//! [`ProcessInvocation`], the values of the accepted shapes, gives a
//! [`ProcessSolution`] or a rejection.
//!
//! This implementation has one strategy, [`Strategy::Reference`]: its plan is a
//! straight-line [`Schedule`] of assignments and checks from the reference
//! determination, and running it computes the reference report of a rejection,
//! the failures on the boundary, as it goes.

use std::fmt;

use crate::{
    case::Contract,
    determine::{
        Determination,
        Reference,
        Unsupported,
        try_determine,
    },
    eval::{
        CallInputs,
        Check,
        Evaluator,
        Failure,
    },
    path::Path,
    profile::Profile,
    rational::Rat,
    sexp::Rel,
    system::{
        DimRef,
        RuleId,
        ShapeId,
        SymId,
        System,
        VarId,
    },
    template::{
        CompleteTemplate,
        Signature,
    },
};

/// A strategy: a way of planning and running solves, with the code that runs
/// its plans.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Strategy {
    /// The reference strategy: the reference determination's assignments and
    /// checks, in a straight line.
    Reference,
}

impl Strategy {
    /// The strategy's name.
    pub fn name(self) -> &'static str {
        match self {
            Strategy::Reference => "reference",
        }
    }
}

/// Which sections a compile keeps.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Select {
    /// That of the first sufficient strategy in list order.
    #[default]
    First,
    /// One from every sufficient strategy.
    All,
}

/// What a compile may use: its strategies, in order of preference, and which
/// sections it keeps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TargetConfig {
    /// The strategies, in order.
    pub strategies: Vec<Strategy>,
    /// Which sections to keep.
    pub select: Select,
}

impl Default for TargetConfig {
    /// The reference strategy alone.
    fn default() -> TargetConfig {
        TargetConfig {
            strategies: vec![Strategy::Reference],
            select: Select::First,
        }
    }
}

/// One step of a schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// Check a given dim against the implicit membership of dims.
    Given(DimRef),
    /// Assign a variable from its definition, and check its membership.
    Assign(VarId),
    /// Evaluate a sym, and check its declared membership.
    Sym(SymId),
    /// Check an accepted dim that defines no variable: `equality`.
    DimCheck(DimRef),
    /// Check a rule that defines no variable.
    RuleCheck(RuleId),
    /// Check a declared requirement over call-time values.
    Requires(usize),
    /// Evaluate a yielded dim, and check its implicit membership.
    Yield(ShapeId, usize),
}

/// A plan: the steps of a solve, in order. Each step's operators' requirements
/// are checked as it evaluates them.
#[derive(Clone, Debug, PartialEq)]
pub struct Schedule {
    /// The reference determination the schedule runs.
    pub reference: Reference,
    /// The steps, in order.
    pub steps: Vec<Step>,
}

impl Schedule {
    /// Plans a solvable contract: given dims, then assignments round by round,
    /// syms, checks and yields.
    fn plan(
        sys: &System,
        reference: &Reference,
    ) -> Schedule {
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
            steps.extend(round.iter().map(|v| Step::Assign(*v)));
        }
        steps.extend((0..sys.syms.len()).map(|s| Step::Sym(SymId(s))));
        steps.extend(reference.dim_checks.iter().map(|d| Step::DimCheck(*d)));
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
        Schedule {
            reference: reference.clone(),
            steps,
        }
    }
}

/// A strategy's section of a template: its plan.
#[derive(Clone, Debug, PartialEq)]
pub struct StrategySection {
    /// The strategy.
    pub strategy: Strategy,
    /// Its generic schedule.
    pub schedule: Schedule,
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
    /// determine, the complete template with prune's marks, and each sufficient
    /// strategy's plan.
    ///
    /// # Errors
    ///
    /// [`Unsupported`] when the profile is beyond this implementation's.
    ///
    /// ```
    /// use dimsolve::{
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
    ///                 rules: {wide: (= w (* b tile))}, accepts: {x: [b]}, yields: {y: [w]}}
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
        if let Determination::Solvable(reference) = &determination {
            for strategy in &target.strategies {
                match strategy {
                    Strategy::Reference => sections.push(StrategySection {
                        strategy: *strategy,
                        schedule: Schedule::plan(&system, reference),
                    }),
                }
                if target.select == Select::First {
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

    /// The strategy sections.
    pub fn sections(&self) -> &[StrategySection] {
        &self.sections
    }

    /// Instantiates the template with parameter values, by parameter
    /// (`spec/stages.md`, instantiate).
    ///
    /// The values are checked against the parameter domain, in order: the
    /// memberships, by name; the rules over parameters alone, by name; the
    /// declared requirements over parameters alone, by name; then every implied
    /// rule and the bound of every parameter-time term, by path, a term's bound
    /// before an implied rule at the same path. The first that fails refuses
    /// the instance. A check whose terms have no value is passed over: a check
    /// inside them fails.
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
        if let Some(refusal) = self.refusal(&values) {
            return InstanceOutcome::Refused(refusal);
        }
        InstanceOutcome::Instantiated(ProcessInstance {
            template: self,
            params: values,
        })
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
        // The implied rules and the bounds, merged by path, a bound first.
        enum Late<'s> {
            Bound(&'s crate::system::BoundCheck),
            Implied(&'s crate::system::Requirement),
        }
        let mut late: Vec<(&Path, u8, Late<'_>)> = sys
            .bounds
            .iter()
            .map(|b| (&b.at, 0, Late::Bound(b)))
            .chain(sys.implied.iter().map(|r| (&r.at, 1, Late::Implied(r))))
            .collect();
        late.sort_by(|a, b| (a.0, a.1).cmp(&(b.0, b.1)));
        'late: for (_, _, check) in late {
            let guards = match &check {
                Late::Bound(b) => &b.guards,
                Late::Implied(r) => &r.guards,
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
        }
    }
}

/// An instance's outcome.
#[derive(Clone, Debug, PartialEq)]
pub enum InstanceOutcome<'t> {
    /// The values are in the parameter domain.
    Instantiated(ProcessInstance<'t>),
    /// They are not.
    Refused(Refusal),
}

/// A template with parameter values in its parameter domain.
#[derive(Clone, Debug, PartialEq)]
pub struct ProcessInstance<'t> {
    template: &'t ProcessTemplate,
    params: Vec<Rat>,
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
    /// Every determined variable's value, by name, sorted.
    pub witness: Vec<(String, Rat)>,
    /// Every shape, accepted then yielded, in written order.
    pub shapes: Vec<(String, Vec<Rat>)>,
}

/// An invocation's outcome.
#[derive(Clone, Debug, PartialEq)]
pub enum InvocationOutcome {
    /// The process solution.
    Accepted(ProcessSolution),
    /// The failures on the boundary, in order: by `at`, then by check, then by
    /// value, with no value first.
    Rejected(Vec<Failure>),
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

    /// Invokes the instance: runs the plan of the template's first strategy
    /// section on the given values. `None` when the template has no section,
    /// because its determination is not solvable.
    ///
    /// # Errors
    ///
    /// [`GivenMismatch`] when the invocation doesn't give each accepted shape
    /// with its number of dims.
    pub fn try_invoke(
        &self,
        invocation: &ProcessInvocation,
    ) -> Result<Option<InvocationOutcome>, GivenMismatch> {
        let sys = &self.template.system;
        let fits = invocation.shapes.len() == sys.accepts.len()
            && invocation
                .shapes
                .iter()
                .zip(&sys.accepts)
                .all(|(g, s)| g.len() == s.dims.len());
        if !fits {
            return Err(GivenMismatch);
        }
        Ok(self
            .template
            .sections
            .first()
            .map(|section| run(sys, &self.params, &section.schedule, &invocation.shapes)))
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
}

/// Runs a schedule on the given values.
pub(crate) fn run(
    sys: &System,
    params: &[Rat],
    schedule: &Schedule,
    givens: &[Vec<Rat>],
) -> InvocationOutcome {
    let mut ev = Evaluator::with_call(
        sys,
        params,
        CallInputs {
            givens,
            defs: &schedule.reference.defs,
        },
    );
    let mut yields: Vec<Vec<Option<Rat>>> = sys
        .yields
        .iter()
        .map(|s| vec![None; s.dims.len()])
        .collect();
    for step in &schedule.steps {
        match *step {
            Step::Given(d) => {
                ev.given(d);
            }
            Step::Assign(v) => {
                ev.var(v);
            }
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
                        Rel::Eq => {
                            ev.fail(Check::Equality, rule.at.clone(), Some(b.clone()), clean)
                        }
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
    }
    if ev.failures().is_empty() {
        let mut witness: Vec<(String, Rat)> = sys
            .vars
            .iter()
            .enumerate()
            .filter(|(_, v)| !v.latent)
            .map(|(i, v)| {
                let value = ev
                    .var(VarId(i))
                    .value
                    .expect("an accepted invocation's variables have values");
                (v.name.clone(), value)
            })
            .collect();
        witness.sort_by(|a, b| a.0.cmp(&b.0));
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
        return InvocationOutcome::Accepted(ProcessSolution { witness, shapes });
    }
    let mut failures: Vec<Failure> = ev
        .failures()
        .iter()
        .filter(|f| f.reported)
        .cloned()
        .collect();
    failures
        .sort_by(|a, b| (&a.at, a.check.name(), &a.value).cmp(&(&b.at, b.check.name(), &b.value)));
    failures.dedup();
    assert!(
        !failures.is_empty(),
        "a rejection reports a failure on the boundary"
    );
    InvocationOutcome::Rejected(failures)
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;
    use crate::{
        determine::implemented_profile,
        read::read_case,
        resolve::resolve_case,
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
            Some(InvocationOutcome::Rejected(fs)) => fs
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

    const BOUNDARY: &str = "
contract:
  for_some: {b: {domain: int, ge: 2}, c: {domain: int, mod: 2}}
  accepts: {x: [b, c, (+ b 1)]}
  yields: {y: [(- b 1)]}
";

    #[test]
    fn rejections_report_the_boundary() {
        let (t, _) = template(BOUNDARY);
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
            panic!()
        };
        assert_eq!(
            failures(i.invoke(&given(&[&[1, 3, 5]]))),
            [
                "membership contract.for_some.b 1",
                "membership contract.for_some.c 3"
            ]
        );
        assert_eq!(
            failures(i.invoke(&given(&[&[2, 4, 5]]))),
            ["equality contract.accepts.x[2] 3"]
        );
        assert_eq!(
            failures(i.invoke(&given(&[&[0, 4, 5]]))),
            ["membership contract.accepts.x[0] 0"]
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
  rules: {fits: (= tile (* 4 (+ pad 1)))}
  requires: {whole: {term: (/ tile 8), domain: int}}
  accepts: {a: [h, (/ h k)]}
instances: {i: {tile: 8, pad: 1, k: 2}}
",
        );
        let r = |vals: [i64; 3]| match t.instantiate(vals.iter().map(|v| Rat::from(*v)).collect()) {
            InstanceOutcome::Instantiated(_) => "instantiated".to_string(),
            InstanceOutcome::Refused(r) => r.to_string(),
        };
        assert_eq!(r([8, 1, 2]), "instantiated");
        assert_eq!(r([0, -1, 2]), "-1 breaks the membership at $values.pad");
        assert_eq!(r([4, 1, 0]), "the rule contract.rules.fits is false");
        assert_eq!(
            r([12, 2, 2]),
            "3/2 breaks the membership at contract.requires.whole"
        );
        assert_eq!(
            r([8, 1, 0]),
            "0 breaks the membership at contract.accepts.a[1]/1"
        );
    }

    #[test]
    fn no_section_beyond_profile() {
        let (t, _) = template("contract: {for_some: {h: {domain: int}}, accepts: {a: [(* 2 h)]}}");
        assert!(t.sections().is_empty());
        let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
            panic!()
        };
        assert_eq!(i.invoke(&given(&[&[4]])), None);
    }

    #[test]
    fn a_divisor_of_zero_at_the_call_taints_its_operator() {
        let (t, _) = template(
            "
contract:
  for_some: {a: {domain: int}, b: {domain: int}}
  let: {q: {be: (/ a b), domain: int}}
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
            ["membership contract.accepts.x[1] 0"]
        );
        assert_eq!(
            failures(i.invoke(&given(&[&[4, 3]]))),
            ["membership contract.let.q 4/3"]
        );
    }

    #[test]
    fn instantiate_refuses_a_parameter_time_term_past_the_bound() {
        let (t, _) = template(
            "
contract:
  params: {t: {domain: int, ge: 0}, u: {domain: rat}}
  for_some: {h: {domain: int, ge: 1}}
  rules: {small: (<= (^ 2 t) (^ 2 40))}
  accepts:
    a: [h, (* h (^ 2 t))]
    b: [(* h (/ 1 u))]
    c: [(* h (^ 3 t))]
    d: [(* h (if (> h 1) (^ 5 t) 1))]
    e: [(* h (if (> t 100) (^ 7 t) 1))]
instances: {i: {t: 1, u: 1}}
",
        );
        let r = |tv: i64, u: i64| match t.instantiate(vec![Rat::from(tv), Rat::from(u)]) {
            InstanceOutcome::Instantiated(_) => "instantiated".to_string(),
            InstanceOutcome::Refused(r) => r.to_string(),
        };
        // The rule reads a value past the bound, so it is passed over, and the
        // bound is reported; it comes before b's divisor by path.
        assert_eq!(
            r(60, 0),
            "the value of contract.accepts.a[1]/1 is past the bound"
        );
        assert_eq!(
            r(34, 0),
            "0 breaks the membership at contract.accepts.b[0]/1/1"
        );
        assert_eq!(
            r(34, 1),
            "the value of contract.accepts.c[0]/1 is past the bound"
        );
        assert_eq!(r(45, 1), "the rule contract.rules.small is false");
        assert_eq!(r(33, 1), "instantiated");
        // d's power is under a call-time guard, and e's under a false one.
        let (t, _) = template(
            "
contract:
  params: {t: {domain: int, ge: 0}}
  for_some: {h: {domain: int, ge: 1}}
  accepts:
    d: [h, (* h (if (> h 1) (^ 5 t) 1))]
    e: [(* h (if (> t 100) (^ 7 t) 1))]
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
                at: Path::root()
                    .key("contract")
                    .key("accepts")
                    .key("e")
                    .index(0)
                    .arg(1)
                    .arg(1)
            })
        );
    }

    #[test]
    fn invoke_fails_a_call_time_term_past_the_bound() {
        let (t, _) = template(
            "
contract:
  for_some: {w: {domain: int, ge: 1}}
  let: {sq: {be: (* w w), domain: int, le: 10}}
  accepts: {x: [w]}
  yields: {y: [(* w w), (+ sq 1), (^ 9 (^ 9 w)), (if (> w 5) (^ 2 60) 1)]}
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
        assert_eq!(
            failures(i.invoke(&given(&[&[2]]))),
            ["bound contract.yields.y[2]"]
        );
        assert_eq!(
            failures(i.invoke(&given(&[&[3]]))),
            ["bound contract.yields.y[2]"]
        );
        // A sym is past the bound at its definition's term; what reads it is
        // tainted, and its membership is not checked.
        assert_eq!(
            failures(i.invoke(&given(&[&[94906266]]))),
            [
                "bound contract.let.sq.be",
                "bound contract.yields.y[0]",
                // 9^w is past the bound already, so its power reads a tainted
                // value.
                "bound contract.yields.y[2]/1",
                "bound contract.yields.y[3]/1",
            ]
        );
    }

    /// L0 contracts with one accepted shape `x` of three dims, and no
    /// parameters.
    const CONTRACTS: [&str; 3] = [
        BOUNDARY,
        "
contract:
  for_some: {b: {domain: int, ge: 1}, c: {domain: int, ge: 1}, n: {domain: int, ge: 1}, w: {domain: int, ge: 1}}
  let: {twice_n: (* 2 n), half: {be: (/ n 2), domain: int}}
  rules: {wide: (= twice_n w), half_rule: (= (+ b c) n), same: (= w (* 2 (+ b c)))}
  requires: {ordered: {term: (- n b), domain: int, ge: 0}}
  accepts: {x: [b, c, (+ b c)]}
  yields: {y: [n, w, (- w 3), half]}
",
        "
contract:
  for_some: {b: {domain: int}, n: {domain: int, ge: 1}, s: {domain: rat}}
  let: {r: (/ n b)}
  rules: {sr: (= s (/ 1 (- n 2)))}
  accepts: {x: [b, n, (* b 2)]}
  yields: {y: [(+ r 1), (* s 0)]}
",
    ];

    fn instance_of(text: &str) -> ProcessTemplate {
        template(text).0
    }

    /// An L0 contract whose values grow with its given values.
    const GROWING: &str = "
contract:
  for_some: {b: {domain: int, ge: 1}, c: {domain: int, ge: 1}, n: {domain: int}}
  let: {sq: (* b b)}
  rules: {nr: (= n (* b c))}
  accepts: {x: [b, c, (+ b c)]}
  yields: {y: [n, sq, (^ c 3), (+ sq n)]}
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
            InvocationOutcome::Rejected(fs) => fs.iter().filter_map(|f| f.value.clone()).collect(),
        }
    }

    /// Which stage reports a value past the bound in a contract with a term
    /// `(* x k)`, where `x` is written, a parameter, or a variable.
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
                "contract: {{for_some: {{h: {{domain: int}}}}, accepts: {{a: [h]}}, yields: {{y: [(* {x} {k})]}}}}"
            ),
            2 => format!(
                "contract: {{params: {{t: {{domain: int}}}}, for_some: {{}}, yields: {{y: [(* t {k})]}}}}\ninstances: {{i: {{t: {x}}}}}"
            ),
            _ => format!(
                "contract: {{for_some: {{w: {{domain: int}}}}, accepts: {{a: [w]}}, yields: {{y: [(* w {k})]}}}}"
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
        };
        if stage == 3 {
            match i.invoke(&given(&[&[x]])) {
                Some(InvocationOutcome::Accepted(_)) => {}
                outcome => return Err(format!("invoke {}", failures(outcome).join(", "))),
            }
        }
        Ok(())
    }

    proptest! {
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
                InvocationOutcome::Rejected(fs) => prop_assert!(!fs.is_empty()),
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
            if let InvocationOutcome::Rejected(fs) = i.invoke(&given(&[&x])).unwrap() {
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
                0 => "read contract.yields.y[0] bound".to_string(),
                1 => "resolve contract.yields.y[0] bound".to_string(),
                2 => "instantiate the value of contract.yields.y[0] is past the bound".to_string(),
                _ => "invoke bound contract.yields.y[0]".to_string(),
            };
            prop_assert_eq!(stage_of_bound(past, k, stage), Err(expected));
        }

        /// The reference report doesn't depend on the order the schedule's steps run in.
        #[test]
        fn the_report_does_not_depend_on_the_schedule(
            which in 0..CONTRACTS.len(),
            x in prop::collection::vec(-3i64..12, 3),
            seed in any::<u64>(),
        ) {
            let t = instance_of(CONTRACTS[which]);
            let section = &t.sections()[0];
            let givens = vec![x.iter().map(|v| Rat::from(*v)).collect::<Vec<_>>()];
            let in_order = run(t.system(), &[], &section.schedule, &givens);
            let mut shuffled = section.schedule.clone();
            // A deterministic shuffle from the seed.
            let n = shuffled.steps.len();
            let mut state = seed | 1;
            for k in (1..n).rev() {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                shuffled.steps.swap(k, (state % (k as u64 + 1)) as usize);
            }
            prop_assert_eq!(run(t.system(), &[], &shuffled, &givens), in_order);
        }
    }
}
