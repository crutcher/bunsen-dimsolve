//! Stage 2, resolve: from a case's tree to the purified [`System`], and its
//! given values checked.
//!
//! Resolve (`spec/stages.md`, resolve; `spec/format.md`, Resolving a case):
//!
//! - resolves names in the expression namespace (params, then `for_some`, then
//!   `let`) and the shape namespace (accepts, then yields), and checks `let`
//!   order;
//! - checks that relations are in a relation's place, and writes out `$if`'s
//!   short forms;
//! - resolves memberships, expanding named classes, and gives each variable its
//!   [`Witness`]: as written, or public when it is named in a dim and internal
//!   otherwise;
//! - purifies: each written sub-expression is a term of the system, with its
//!   binding time;
//! - finds the operators' and the positions' requirements, decides constant
//!   guards, checks constant requirements (`operand_domain`), and classifies
//!   the rest as implied rules or call requirements;
//! - checks the bound of every constant term whose guards hold (`bound`), and
//!   lists the parameter-time terms whose bound instantiate checks;
//! - checks the written rules and the declared requirements over constants
//!   alone (`never_holds`), and leaves them out of the system;
//! - checks the given values: instances and invocations.
//!
//! Every problem is reported at a written term's path or at a given value. An
//! instance's problems are its own, kept in its [`InstanceValues`], and not
//! the case's (`spec/format.md`, `instances`).

use std::collections::BTreeMap;

use crate::{
    case::{
        Case,
        Entry,
        Located,
        MembershipDecl,
    },
    eval::Evaluator,
    expr::{
        Expr,
        Op,
        Rel,
    },
    membership::{
        Domain,
        Membership,
        Witness,
    },
    path::Path,
    problem::{
        ProblemCode,
        Problems,
    },
    rational::Rat,
    system::{
        BindingTime,
        BoundCheck,
        Declared,
        Dim,
        DivId,
        Division,
        Guard,
        GuardSide,
        NameRef,
        Operand,
        Param,
        ParamId,
        Part,
        Relation,
        Requirement,
        Rule,
        Shape,
        Sym,
        SymId,
        System,
        Term,
        TermId,
        TermKind,
        VarId,
        Variable,
        Writes,
    },
};

/// A resolved instance: a value for each parameter, by parameter, or the
/// instance's own problems.
#[derive(Clone, Debug, PartialEq)]
pub struct InstanceValues {
    /// The instance's name.
    pub name: String,
    /// Its entry's path.
    pub at: Path,
    /// The parameters' values, in [`System::params`] order; or the problems
    /// at paths inside the instance, read's or resolve's, which make it
    /// `invalid` (`spec/format.md`, `instances`).
    pub values: Result<Vec<Rat>, Problems>,
}

/// Matches named parameter values to a system's parameters (`spec/format.md`,
/// `instances`): one value for each parameter, and nothing else. A value for
/// a name that is not a parameter is `given_mismatch` at the value; a
/// parameter with no value is `given_mismatch` at `at`, the values as a whole.
/// A name given twice keeps its last value.
///
/// # Errors
///
/// The problems, when there are any.
///
/// ```
/// use caliper_contracts::{
///     path::Path,
///     rational::Rat,
///     read::read_case,
///     resolve::{
///         param_values,
///         resolve_case,
///     },
/// };
///
/// let case = read_case(
///     "contract: {params: {k: {domain: int}, t: {domain: int}}, for_some: {}, yields: {y: [k, t]}}
/// instances: {}",
/// )
/// .unwrap();
/// let sys = resolve_case(&case).unwrap().system;
/// let at = Path::values();
/// let given = [("t", Path::value("t"), Rat::from(4)), ("k", Path::value("k"), Rat::from(2))];
/// assert_eq!(
///     param_values(&sys, &at, given.iter().map(|(n, p, v)| (*n, p, v))),
///     Ok(vec![Rat::from(2), Rat::from(4)])
/// );
/// let typo = [("k", Path::value("k"), Rat::from(2)), ("tile", Path::value("tile"), Rat::from(4))];
/// let found: Vec<String> = param_values(&sys, &at, typo.iter().map(|(n, p, v)| (*n, p, v)))
///     .unwrap_err()
///     .iter()
///     .map(|p| format!("{} {}", p.at, p.code))
///     .collect();
/// assert_eq!(found, ["$values given_mismatch", "$values.tile given_mismatch"]);
/// ```
pub fn param_values<'v>(
    sys: &System,
    at: &Path,
    given: impl IntoIterator<Item = (&'v str, &'v Path, &'v Rat)>,
) -> Result<Vec<Rat>, Problems> {
    let mut problems = Problems::default();
    let mut values: Vec<Option<Rat>> = vec![None; sys.params.len()];
    for (name, value_at, value) in given {
        match sys.params.iter().position(|p| p.name == name) {
            Some(i) => values[i] = Some(value.clone()),
            None => problems.add(value_at.clone(), ProblemCode::GivenMismatch),
        }
    }
    if values.iter().any(Option::is_none) {
        problems.add(at.clone(), ProblemCode::GivenMismatch);
    }
    if problems.is_empty() {
        Ok(values.into_iter().flatten().collect())
    } else {
        Err(problems)
    }
}

/// A resolved invocation: its instance, and the given values of each accepted
/// shape.
#[derive(Clone, Debug, PartialEq)]
pub struct GivenInvocation {
    /// The invocation's id.
    pub name: String,
    /// Its entry's path.
    pub at: Path,
    /// Its instance's index in [`ResolvedCase::instances`], when the case has
    /// instances.
    pub instance: Option<usize>,
    /// The given values, in [`System::accepts`] order.
    pub shapes: Vec<Vec<Rat>>,
}

/// What resolve gives: the system, and the case's given values, checked.
#[derive(Clone, Debug, PartialEq)]
pub struct ResolvedCase {
    /// The purified system.
    pub system: System,
    /// The instances, when the case has them.
    pub instances: Option<Vec<InstanceValues>>,
    /// The invocations.
    pub invocations: Vec<GivenInvocation>,
}

/// Resolves a case that read gave.
///
/// # Errors
///
/// The case's problems, when it has any.
///
/// ```
/// use caliper_contracts::{
///     read::read_case,
///     resolve::resolve_case,
/// };
///
/// let case = read_case(
///     "contract: {params: {k: {domain: int}}, for_some: {h: {domain: rat}}, accepts: {a: [h, [$ratio, h, k]]}}
/// instances: {i: {k: 2}}",
/// )
/// .unwrap();
/// let resolved = resolve_case(&case).unwrap();
/// let implied: Vec<String> = resolved.system.implied.iter().map(|r| r.at.to_string()).collect();
/// assert_eq!(implied, ["accepts.a[1].$ratio[1]"]);
///
/// let bad = read_case("contract: {for_some: {h: {domain: rat}}, accepts: {a: [[$ratio, h, [$sub, 2, 2]], q]}}").unwrap();
/// let problems: Vec<String> = resolve_case(&bad)
///     .unwrap_err()
///     .iter()
///     .map(|p| format!("{} {}", p.at, p.code))
///     .collect();
/// assert_eq!(
///     problems,
///     [
///         "accepts.a[0].$ratio[1] operand_domain",
///         "accepts.a[1] unknown_name"
///     ]
/// );
/// ```
pub fn resolve_case(case: &Case) -> Result<ResolvedCase, Problems> {
    let mut b = Builder::default();

    // The expression namespace: params, then for_some, then let, the first
    // definition of each name winning.
    let params = case.contract.params.as_deref().unwrap_or_default();
    for e in params {
        let m = b.membership(&e.value, false).0;
        if b.declare(e, NameRef::Param(ParamId(b.params.len()))) {
            b.params.push(Param {
                name: e.name.clone(),
                at: e.at.clone(),
                membership: m,
            });
        }
    }
    // A variable named anywhere in a dim is public by default; any other is
    // internal.
    let in_dims: std::collections::BTreeSet<&str> = case
        .contract
        .accepts
        .iter()
        .chain(&case.contract.yields)
        .flat_map(|shape| &shape.value)
        .flat_map(|dim| dim.value.names())
        .collect();
    for e in &case.contract.for_some {
        let (m, written) = b.membership(&e.value, true);
        let witness = written.unwrap_or(if in_dims.contains(e.name.as_str()) {
            Witness::Public
        } else {
            Witness::Internal
        });
        if b.declare(e, NameRef::Var(VarId(b.vars.len()))) {
            b.vars.push(Variable {
                name: e.name.clone(),
                at: e.at.clone(),
                membership: m,
                witness,
            });
        }
    }
    // Each let entry's sym, when its name is new: its position among the
    // entries, and its id.
    let mut let_syms: Vec<Option<SymId>> = Vec::new();
    let mut next_sym = 0;
    for e in &case.contract.lets {
        if b.declare(e, NameRef::Sym(SymId(next_sym))) {
            let_syms.push(Some(SymId(next_sym)));
            next_sym += 1;
        } else {
            let_syms.push(None);
        }
    }
    b.let_positions = let_syms
        .iter()
        .enumerate()
        .filter_map(|(i, s)| s.map(|s| (s, i)))
        .collect();
    for (i, e) in case.contract.lets.iter().enumerate() {
        b.current_let = Some(i);
        let def = b.value(&e.value.be.value, &e.value.be.at);
        b.current_let = None;
        let membership = e
            .value
            .membership
            .as_ref()
            .map(|m| b.membership(m, false).0);
        if let_syms[i].is_some() {
            b.syms.push(Sym {
                name: e.name.clone(),
                at: e.at.clone(),
                def,
                membership,
            });
        }
    }

    // Rules and declared requirements.
    let mut rules = Vec::new();
    for e in &case.contract.rules {
        let relation = b.relation(&e.value, &e.at);
        let bt = b.bt(relation.lhs).max(b.bt(relation.rhs));
        rules.push(Rule {
            name: e.name.clone(),
            relation,
            bt,
        });
    }
    let mut requires = Vec::new();
    for e in &case.contract.requires {
        let when: Vec<Relation> = e
            .value
            .when
            .iter()
            .map(|g| b.relation(&g.value, &g.at))
            .collect();
        let term = b.value(&e.value.term.value, &e.value.term.at);
        let membership = b.membership(&e.value.membership, false).0;
        let bt = when
            .iter()
            .map(|r| b.bt(r.lhs).max(b.bt(r.rhs)))
            .fold(b.bt(term), BindingTime::max);
        requires.push(Declared {
            name: e.name.clone(),
            at: e.at.clone(),
            term,
            when,
            membership,
            bt,
        });
    }

    // Shapes, in their own namespace.
    let mut shape_names: BTreeMap<String, ()> = BTreeMap::new();
    let mut shapes = |b: &mut Builder, entries: &[Entry<Vec<Located<Expr>>>]| -> Vec<Shape> {
        entries
            .iter()
            .map(|e| {
                if shape_names.insert(e.name.clone(), ()).is_some() {
                    b.problems.add(e.at.clone(), ProblemCode::DuplicateName);
                }
                Shape {
                    name: e.name.clone(),
                    at: e.at.clone(),
                    dims: e
                        .value
                        .iter()
                        .map(|d| Dim {
                            at: d.at.clone(),
                            term: b.value(&d.value, &d.at),
                        })
                        .collect(),
                }
            })
            .collect()
    };
    let accepts = shapes(&mut b, &case.contract.accepts);
    let yields = shapes(&mut b, &case.contract.yields);

    let mut system = System {
        params: std::mem::take(&mut b.params),
        vars: std::mem::take(&mut b.vars),
        syms: std::mem::take(&mut b.syms),
        terms: std::mem::take(&mut b.terms),
        accepts,
        yields,
        rules,
        requires,
        implied: Vec::new(),
        call: Vec::new(),
        bounds: Vec::new(),
        divisions: Vec::new(),
        writes: Vec::new(),
        seals: Vec::new(),
    };
    requirements(&mut system, &b.poisoned, &mut b.problems);
    bounds(&mut system, &b.poisoned, &mut b.problems);
    constant_rules(&mut system, &mut b.problems);
    open_divisions(&mut system);
    let (instances, invocations) = givens(case, &system, &mut b.problems);

    if b.problems.is_empty() {
        Ok(ResolvedCase {
            system,
            instances,
            invocations,
        })
    } else {
        Err(b.problems)
    }
}

#[derive(Default)]
struct Builder {
    problems: Problems,
    names: BTreeMap<String, NameRef>,
    params: Vec<Param>,
    vars: Vec<Variable>,
    syms: Vec<Sym>,
    terms: Vec<Term>,
    /// Terms that stand in for something with a problem: never constant, and
    /// never evaluated.
    poisoned: Vec<bool>,
    /// Each sym's position among the `let` entries.
    let_positions: BTreeMap<SymId, usize>,
    /// The position of the `let` entry being resolved.
    current_let: Option<usize>,
}

impl Builder {
    /// Declares a name; `false`, with `duplicate_name`, when it is already
    /// defined.
    fn declare<T>(
        &mut self,
        e: &Entry<T>,
        r: NameRef,
    ) -> bool {
        if self.names.contains_key(&e.name) {
            self.problems.add(e.at.clone(), ProblemCode::DuplicateName);
            false
        } else {
            self.names.insert(e.name.clone(), r);
            true
        }
    }

    /// A membership; with problems, a stand-in.
    fn membership(
        &mut self,
        decl: &MembershipDecl,
        in_for_some: bool,
    ) -> (Membership, Option<Witness>) {
        match Membership::resolve(decl, in_for_some) {
            Ok(m) => m,
            Err(ps) => {
                self.problems.extend(ps);
                (Membership::of(Domain::Rat), None)
            }
        }
    }

    fn bt(
        &self,
        id: TermId,
    ) -> BindingTime {
        self.terms[id.0].bt
    }

    fn push(
        &mut self,
        at: &Path,
        kind: TermKind,
        bt: BindingTime,
        poisoned: bool,
    ) -> TermId {
        self.terms.push(Term {
            at: at.clone(),
            kind,
            bt,
        });
        self.poisoned.push(poisoned);
        TermId(self.terms.len() - 1)
    }

    fn poison(
        &mut self,
        at: &Path,
    ) -> TermId {
        self.push(at, TermKind::Num(Rat::zero()), BindingTime::Call, true)
    }

    /// A value position.
    fn value(
        &mut self,
        e: &Expr,
        at: &Path,
    ) -> TermId {
        match e {
            Expr::Num(n) => self.push(at, TermKind::Num(n.clone()), BindingTime::Constant, false),
            Expr::Name(name) => match self.lookup(name, at) {
                Some(r) => {
                    let (bt, poisoned) = match r {
                        NameRef::Param(_) => (BindingTime::Parameter, false),
                        NameRef::Var(_) => (BindingTime::Call, false),
                        NameRef::Sym(s) => {
                            let def = self.syms[s.0].def;
                            (self.bt(def), self.poisoned[def.0])
                        }
                    };
                    self.push(at, TermKind::Ref(r), bt, poisoned)
                }
                None => self.poison(at),
            },
            Expr::Rel(rel, a, b) => {
                self.problems.add(at.clone(), ProblemCode::RelationPosition);
                self.value(a, &at.step(rel.word(), 0));
                self.value(b, &at.step(rel.word(), 1));
                self.poison(at)
            }
            Expr::Op(Op::If, args) => {
                let cond = self.relation(&args[0], &at.step(Op::If.word(), 0));
                let then = match args.get(1) {
                    Some(t) => self.value(t, &at.step(Op::If.word(), 1)),
                    None => self.push(
                        &at.step(Op::If.word(), 1),
                        TermKind::Num(Rat::one()),
                        BindingTime::Constant,
                        false,
                    ),
                };
                let otherwise = match args.get(2) {
                    Some(t) => self.value(t, &at.step(Op::If.word(), 2)),
                    None => self.push(
                        &at.step(Op::If.word(), 2),
                        TermKind::Num(Rat::zero()),
                        BindingTime::Constant,
                        false,
                    ),
                };
                let ids = [cond.lhs, cond.rhs, then, otherwise];
                let bt = ids
                    .iter()
                    .map(|i| self.bt(*i))
                    .max()
                    .unwrap_or(BindingTime::Constant);
                let poisoned = ids.iter().any(|i| self.poisoned[i.0]);
                self.push(at, TermKind::If(cond, then, otherwise), bt, poisoned)
            }
            Expr::Op(op, args) => {
                let ids: Vec<TermId> = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| self.value(a, &at.step(op.word(), i)))
                    .collect();
                let bt = ids
                    .iter()
                    .map(|i| self.bt(*i))
                    .max()
                    .unwrap_or(BindingTime::Constant);
                let poisoned = ids.iter().any(|i| self.poisoned[i.0]);
                self.push(at, TermKind::Op(*op, ids), bt, poisoned)
            }
        }
    }

    /// A relation position; a value there is `relation_position`.
    fn relation(
        &mut self,
        e: &Expr,
        at: &Path,
    ) -> Relation {
        match e {
            Expr::Rel(rel, a, b) => Relation {
                at: at.clone(),
                rel: *rel,
                lhs: self.value(a, &at.step(rel.word(), 0)),
                rhs: self.value(b, &at.step(rel.word(), 1)),
            },
            _ => {
                self.problems.add(at.clone(), ProblemCode::RelationPosition);
                let lhs = self.value_inside(e, at);
                Relation {
                    at: at.clone(),
                    rel: Rel::Eq,
                    lhs,
                    rhs: lhs,
                }
            }
        }
    }

    /// A value given where a relation belongs: its own problems are found, and
    /// it stands in poisoned.
    fn value_inside(
        &mut self,
        e: &Expr,
        at: &Path,
    ) -> TermId {
        self.value(e, at);
        self.poison(at)
    }

    fn lookup(
        &mut self,
        name: &str,
        at: &Path,
    ) -> Option<NameRef> {
        match self.names.get(name) {
            None => {
                self.problems.add(at.clone(), ProblemCode::UnknownName);
                None
            }
            Some(NameRef::Sym(s)) => {
                let position = self.let_positions[s];
                match self.current_let {
                    Some(current) if position >= current => {
                        self.problems.add(at.clone(), ProblemCode::LetOrder);
                        None
                    }
                    _ if s.0 >= self.syms.len() => {
                        // A sym not yet resolved, read outside `let`: never,
                        // since every `let` entry is resolved before any other
                        // expression.
                        None
                    }
                    _ => Some(NameRef::Sym(*s)),
                }
            }
            Some(r) => Some(*r),
        }
    }
}

/// Finds every requirement, decides constant guards, checks constant
/// requirements, and classifies the rest.
fn requirements(
    sys: &mut System,
    poisoned: &[bool],
    problems: &mut Problems,
) {
    let mut found: Vec<Requirement> = Vec::new();
    let req = |found: &mut Vec<Requirement>,
               sys: &System,
               at: Path,
               operand: Operand,
               membership,
               guards| {
        let bt = match operand {
            Operand::Term(t) => sys.term(t).bt,
            Operand::Sym(s) => sys.term(sys.syms[s.0].def).bt,
        };
        found.push(Requirement {
            at,
            operand,
            membership,
            guards,
            bt,
        });
    };
    for shape in &sys.accepts {
        for d in &shape.dims {
            walk(sys, d.term, &[], &mut found);
        }
    }
    for shape in &sys.yields {
        for d in &shape.dims {
            walk(sys, d.term, &[], &mut found);
            req(
                &mut found,
                sys,
                d.at.clone(),
                Operand::Term(d.term),
                Membership::int_ge_1(),
                vec![],
            );
        }
    }
    for (i, s) in sys.syms.iter().enumerate() {
        walk(sys, s.def, &[], &mut found);
        if let Some(m) = &s.membership {
            req(
                &mut found,
                sys,
                s.at.clone(),
                Operand::Sym(SymId(i)),
                m.clone(),
                vec![],
            );
        }
    }
    for r in &sys.rules {
        walk(sys, r.relation.lhs, &[], &mut found);
        walk(sys, r.relation.rhs, &[], &mut found);
    }
    for d in &sys.requires {
        let mut guards = Vec::new();
        for g in &d.when {
            walk(sys, g.lhs, &guards, &mut found);
            walk(sys, g.rhs, &guards, &mut found);
            guards.push(guard_of(g, false));
        }
        walk(sys, d.term, &guards, &mut found);
    }

    let side_poisoned = |s: &GuardSide| side_poisoned(poisoned, s);
    let mut ev = Evaluator::constant(sys);
    let mut implied = Vec::new();
    let mut call = Vec::new();
    'each: for mut r in found {
        let operand_term = match r.operand {
            Operand::Term(t) => t,
            Operand::Sym(s) => sys.syms[s.0].def,
        };
        if poisoned[operand_term.0]
            || r.guards
                .iter()
                .any(|g| side_poisoned(&g.lhs) || side_poisoned(&g.rhs))
        {
            continue;
        }
        // Constant guards are decided here.
        let mut kept = Vec::new();
        for g in std::mem::take(&mut r.guards) {
            if side_bt(sys, &g.lhs).max(side_bt(sys, &g.rhs)) == BindingTime::Constant {
                match ev.guard(&g).0 {
                    None | Some(false) => continue 'each,
                    Some(true) => {}
                }
            } else {
                kept.push(g);
            }
        }
        r.guards = kept;
        let guards_bt = r
            .guards
            .iter()
            .map(|g| side_bt(sys, &g.lhs).max(side_bt(sys, &g.rhs)))
            .max()
            .unwrap_or(BindingTime::Constant);
        if r.bt == BindingTime::Constant {
            match ev.operand(r.operand).value {
                None => continue,
                Some(q) if r.membership.contains(&q) => continue,
                Some(_) if r.guards.is_empty() => {
                    problems.add(r.at.clone(), ProblemCode::OperandDomain);
                    continue;
                }
                Some(_) => {}
            }
        }
        r.bt = r.bt.max(guards_bt);
        if r.bt.is_parameter_time() {
            implied.push(r);
        } else {
            call.push(r);
        }
    }
    implied.sort_by(|a, b| a.at.cmp(&b.at));
    call.sort_by(|a, b| a.at.cmp(&b.at));
    sys.implied = implied;
    sys.call = call;
}

/// A guard side's binding time.
fn side_bt(
    sys: &System,
    s: &GuardSide,
) -> BindingTime {
    match s {
        GuardSide::Term(t) => sys.term(*t).bt,
        GuardSide::Const(_) => BindingTime::Constant,
    }
}

/// Whether a guard side stands in for something with a problem.
fn side_poisoned(
    poisoned: &[bool],
    s: &GuardSide,
) -> bool {
    matches!(s, GuardSide::Term(t) if poisoned[t.0])
}

/// Classifies every term's bound by the latest binding time of the term and its
/// guards (`spec/stages.md`, Values past the bound): a constant term whose
/// guards hold and whose value is past the bound is `bound`; a parameter-time
/// one is listed in [`System::bounds`], for instantiate; a call-time one is
/// checked as invoke evaluates it. Only an operator's value can be past the
/// bound by itself: a number is bounded at read, a reference to a name takes
/// the name's value, checked where it is computed, and an `$if` takes its
/// branch's.
fn bounds(
    sys: &mut System,
    poisoned: &[bool],
    problems: &mut Problems,
) {
    let mut found: Vec<(TermId, Vec<Guard>)> = Vec::new();
    for shape in sys.accepts.iter().chain(&sys.yields) {
        for d in &shape.dims {
            nodes(sys, d.term, &[], &mut found);
        }
    }
    for s in &sys.syms {
        nodes(sys, s.def, &[], &mut found);
    }
    for r in &sys.rules {
        nodes(sys, r.relation.lhs, &[], &mut found);
        nodes(sys, r.relation.rhs, &[], &mut found);
    }
    for d in &sys.requires {
        let mut guards = Vec::new();
        for g in &d.when {
            nodes(sys, g.lhs, &guards, &mut found);
            nodes(sys, g.rhs, &guards, &mut found);
            guards.push(guard_of(g, false));
        }
        nodes(sys, d.term, &guards, &mut found);
    }

    let mut ev = Evaluator::constant(sys);
    let mut checks = Vec::new();
    'each: for (term, guards) in found {
        if poisoned[term.0]
            || !matches!(sys.term(term).kind, TermKind::Op(..))
            || guards
                .iter()
                .any(|g| side_poisoned(poisoned, &g.lhs) || side_poisoned(poisoned, &g.rhs))
        {
            continue;
        }
        // Constant guards are decided here.
        let mut kept = Vec::new();
        for g in guards {
            if side_bt(sys, &g.lhs).max(side_bt(sys, &g.rhs)) == BindingTime::Constant {
                if ev.guard(&g).0 != Some(true) {
                    continue 'each;
                }
            } else {
                kept.push(g);
            }
        }
        let bt = kept
            .iter()
            .map(|g| side_bt(sys, &g.lhs).max(side_bt(sys, &g.rhs)))
            .fold(sys.term(term).bt, BindingTime::max);
        let at = sys.term(term).at.clone();
        match bt {
            BindingTime::Constant => {
                if ev.is_past_bound(term) {
                    problems.add(at, ProblemCode::Bound);
                }
            }
            BindingTime::Parameter => checks.push(BoundCheck {
                at,
                term,
                guards: kept,
            }),
            BindingTime::Call => {}
        }
    }
    checks.sort_by(|a, b| a.at.cmp(&b.at));
    sys.bounds = checks;
}

/// Collects every term in a term's tree, with the guards of its context. A
/// sym's name is not followed: its definition is walked once, as its own root.
fn nodes(
    sys: &System,
    id: TermId,
    guards: &[Guard],
    found: &mut Vec<(TermId, Vec<Guard>)>,
) {
    found.push((id, guards.to_vec()));
    match &sys.term(id).kind {
        TermKind::Num(_) | TermKind::Ref(_) => {}
        TermKind::Op(_, args) => {
            for a in args {
                nodes(sys, *a, guards, found);
            }
        }
        TermKind::If(r, t, e) => {
            nodes(sys, r.lhs, guards, found);
            nodes(sys, r.rhs, guards, found);
            let mut then_guards = guards.to_vec();
            then_guards.push(guard_of(r, false));
            nodes(sys, *t, &then_guards, found);
            let mut else_guards = guards.to_vec();
            else_guards.push(guard_of(r, true));
            nodes(sys, *e, &else_guards, found);
        }
    }
}

/// Checks the written rules and the declared requirements over constants
/// alone, and leaves them out of the system, so that no later stage checks
/// them again (`spec/stages.md`, resolve).
///
/// A rule that doesn't hold, or a declared requirement whose guards hold and
/// whose term is outside its membership, is `never_holds`. One that reads a
/// value with no value, or a value outside a membership, is passed over: the
/// requirement inside it that failed is the one reported.
fn constant_rules(
    sys: &mut System,
    problems: &mut Problems,
) {
    let mut ev = Evaluator::constant(sys);
    for r in &sys.rules {
        if r.bt == BindingTime::Constant && ev.relation(&r.relation) == (Some(false), false) {
            problems.add(r.relation.at.clone(), ProblemCode::NeverHolds);
        }
    }
    'declared: for d in &sys.requires {
        if d.bt != BindingTime::Constant {
            continue;
        }
        for g in &d.when {
            if ev.relation(g) != (Some(true), false) {
                continue 'declared;
            }
        }
        let v = ev.term(d.term);
        if let (Some(q), false) = (&v.value, v.tainted)
            && !d.membership.contains(q)
        {
            problems.add(d.at.clone(), ProblemCode::NeverHolds);
        }
    }
    sys.rules.retain(|r| r.bt != BindingTime::Constant);
    sys.requires.retain(|d| d.bt != BindingTime::Constant);
}

/// Finds the opened divisions (`spec/levels.md`, L3, Divisions and Opening):
/// each `$div`, `$mod`, `$floor` and `$ceil` whose dividend reads a variable,
/// and whose divisor reads none, grouped by the written forms of their
/// dividends and divisors. `[$floor, e]` divides `e` by 1, and `[$ceil, e]`
/// divides `[$neg, e]` by 1. Each division is at its first term in path order,
/// and the divisions are in path order.
fn open_divisions(sys: &mut System) {
    let mut groups: BTreeMap<(String, String), Vec<TermId>> = BTreeMap::new();
    for (i, term) in sys.terms.iter().enumerate() {
        let TermKind::Op(op, args) = &term.kind else {
            continue;
        };
        let (dividend, divisor) = match op {
            Op::Quot | Op::Rem => (sys.print(args[0]).to_string(), Some(args[1])),
            Op::Floor => (sys.print(args[0]).to_string(), None),
            Op::Ceil => (format!("[$neg, {}]", sys.print(args[0])), None),
            _ => continue,
        };
        if sys.vars_read(args[0]).is_empty()
            || divisor.is_some_and(|c| !sys.vars_read(c).is_empty())
        {
            continue;
        }
        let divisor = divisor.map_or_else(|| "1".to_string(), |c| sys.print(c).to_string());
        groups
            .entry((dividend, divisor))
            .or_default()
            .push(TermId(i));
    }
    let mut divisions: Vec<Division> = groups
        .into_values()
        .map(|mut terms| {
            terms.sort_by(|a, b| sys.term(*a).at.cmp(&sys.term(*b).at));
            let first = sys.term(terms[0]);
            let TermKind::Op(op, args) = &first.kind else {
                unreachable!("a division's terms apply an operator")
            };
            Division {
                at: first.at.clone(),
                defining_at: first.at.step(op.word(), 0),
                dividend: args[0],
                negated: *op == Op::Ceil,
                divisor: args.get(1).copied(),
                terms,
            }
        })
        .collect();
    divisions.sort_by(|a, b| a.at.cmp(&b.at));
    let mut writes = vec![None; sys.terms.len()];
    for (d, division) in divisions.iter().enumerate() {
        for t in &division.terms {
            let TermKind::Op(op, _) = sys.term(*t).kind else {
                unreachable!("a division's terms apply an operator")
            };
            writes[t.0] = Some(Writes {
                division: DivId(d),
                part: if op == Op::Rem {
                    Part::Remainder
                } else {
                    Part::Quotient
                },
                negated: op == Op::Ceil,
            });
        }
    }
    sys.divisions = divisions;
    sys.writes = writes;
}

fn guard_of(
    r: &Relation,
    negated: bool,
) -> Guard {
    Guard {
        rel: if negated { r.rel.negated() } else { r.rel },
        lhs: GuardSide::Term(r.lhs),
        rhs: GuardSide::Term(r.rhs),
    }
}

/// Collects the operators' requirements in a term's tree, under the guards of
/// its context. A sym's name is not followed: its definition is walked once, as
/// its own root.
fn walk(
    sys: &System,
    id: TermId,
    guards: &[Guard],
    found: &mut Vec<Requirement>,
) {
    let mut req = |operand: TermId, membership: Membership, guards: Vec<Guard>| {
        let t = sys.term(operand);
        found.push(Requirement {
            at: t.at.clone(),
            operand: Operand::Term(operand),
            membership,
            guards,
            bt: t.bt,
        });
    };
    match &sys.term(id).kind {
        TermKind::Num(_) | TermKind::Ref(_) => {}
        TermKind::Op(op, args) => {
            match op {
                Op::Ratio => req(args[1], Membership::rat_ne_0(), guards.to_vec()),
                Op::Quot | Op::Rem => req(args[1], Membership::rat_gt_0(), guards.to_vec()),
                Op::Pow => {
                    req(args[1], Membership::of(Domain::Int), guards.to_vec());
                    let mut base_guards = guards.to_vec();
                    base_guards.push(Guard {
                        rel: Rel::Lt,
                        lhs: GuardSide::Term(args[1]),
                        rhs: GuardSide::Const(Rat::zero()),
                    });
                    req(args[0], Membership::rat_ne_0(), base_guards);
                }
                _ => {}
            }
            for a in args {
                walk(sys, *a, guards, found);
            }
        }
        TermKind::If(r, t, e) => {
            walk(sys, r.lhs, guards, found);
            walk(sys, r.rhs, guards, found);
            let mut then_guards = guards.to_vec();
            then_guards.push(guard_of(r, false));
            walk(sys, *t, &then_guards, found);
            let mut else_guards = guards.to_vec();
            else_guards.push(guard_of(r, true));
            walk(sys, *e, &else_guards, found);
        }
    }
}

/// Checks the given values against the contract.
fn givens(
    case: &Case,
    sys: &System,
    problems: &mut Problems,
) -> (Option<Vec<InstanceValues>>, Vec<GivenInvocation>) {
    let has_params = case.contract.params.is_some();
    let instances_at = Path::case().key("instances");
    if has_params != case.instances.is_some() {
        problems.add(instances_at.clone(), ProblemCode::GivenMismatch);
    }
    // An instance's problems are its own: read's, or else resolve's.
    let instances = case.instances.as_ref().map(|entries| {
        entries
            .iter()
            .map(|e| InstanceValues {
                name: e.name.clone(),
                at: e.at.clone(),
                values: e.value.values.clone().and_then(|given| {
                    param_values(
                        sys,
                        &e.at,
                        given.iter().map(|v| (v.name.as_str(), &v.at, &v.value)),
                    )
                }),
            })
            .collect::<Vec<_>>()
    });

    let accepts: BTreeMap<&str, usize> = sys
        .accepts
        .iter()
        .enumerate()
        .map(|(i, s)| (s.name.as_str(), i))
        .collect();
    let yields: BTreeMap<&str, ()> = sys.yields.iter().map(|s| (s.name.as_str(), ())).collect();
    let invocations = case
        .invocations
        .iter()
        .map(|e| {
            let inv = &e.value;
            let instance = match (&inv.instance, &instances) {
                (Some(name), Some(list)) => {
                    let found = list.iter().position(|i| i.name == name.value);
                    if found.is_none() {
                        problems.add(name.at.clone(), ProblemCode::UnknownName);
                    }
                    found
                }
                (Some(name), None) => {
                    problems.add(name.at.clone(), ProblemCode::GivenMismatch);
                    None
                }
                (None, Some(_)) => {
                    problems.add(e.at.clone(), ProblemCode::GivenMismatch);
                    None
                }
                (None, None) => None,
            };
            let mut shapes: Vec<Option<Vec<Rat>>> = vec![None; sys.accepts.len()];
            for given in &inv.shapes {
                match accepts.get(given.name.as_str()) {
                    Some(i) => {
                        if given.value.len() != sys.accepts[*i].dims.len() {
                            problems.add(given.at.clone(), ProblemCode::GivenMismatch);
                        }
                        shapes[*i] = Some(given.value.clone());
                    }
                    None if yields.contains_key(given.name.as_str()) => {
                        problems.add(given.at.clone(), ProblemCode::GivenMismatch)
                    }
                    None => problems.add(given.at.clone(), ProblemCode::UnknownName),
                }
            }
            if shapes.iter().any(Option::is_none) {
                problems.add(e.at.clone(), ProblemCode::GivenMismatch);
            }
            GivenInvocation {
                name: e.name.clone(),
                at: e.at.clone(),
                instance,
                shapes: shapes.into_iter().map(Option::unwrap_or_default).collect(),
            }
        })
        .collect();
    (instances, invocations)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::read::read_case;

    fn problems(text: &str) -> Vec<String> {
        let case = read_case(text).expect("the case reads");
        match resolve_case(&case) {
            Ok(_) => vec![],
            Err(ps) => ps.iter().map(|p| format!("{} {}", p.at, p.code)).collect(),
        }
    }

    fn resolved(text: &str) -> ResolvedCase {
        resolve_case(&read_case(text).expect("the case reads")).expect("the case resolves")
    }

    #[test]
    fn a_variable_named_in_a_dim_is_public_by_default() {
        // `a` is in an accepted dim, `y` in a yielded one, deep in a term;
        // `s` is read only through a sym, and `r` only by a rule; `p` and `q`
        // say what they are.
        let sys = resolved(
            "contract:
  for_some: {a: {domain: int}, y: {domain: int}, s: {domain: int}, r: {domain: int},
             p: {domain: int, witness: public}, q: {domain: int, witness: internal}}
  let: {t: [$mul, s, 2]}
  rules: {e: [$eq, r, [$add, a, p]]}
  accepts: {x: [a, t, q]}
  yields: {z: [[$add, 1, [$mul, y, 2]]]}",
        )
        .system;
        let got: Vec<(String, Witness)> = sys
            .vars
            .iter()
            .map(|v| (v.name.clone(), v.witness))
            .collect();
        let want = [
            ("a", Witness::Public),
            ("y", Witness::Public),
            ("s", Witness::Internal),
            ("r", Witness::Internal),
            ("p", Witness::Public),
            ("q", Witness::Internal),
        ];
        assert_eq!(got, want.map(|(n, w)| (n.to_string(), w)));
    }

    #[test]
    fn witness_is_a_for_some_word() {
        assert_eq!(
            problems(
                "contract: {params: {k: {domain: int, witness: public}}, for_some: {h: {domain: int, witness: hidden}},
  let: {t: {be: h, domain: int, witness: internal}},
  requires: {q: {term: h, domain: int, witness: public}}, accepts: {x: [h, t]}}
instances: {i: {k: 1}}"
            ),
            [
                "for_some.h.witness membership_form",
                "let.t.witness membership_form",
                "params.k.witness membership_form",
                "requires.q.witness membership_form",
            ]
        );
    }

    #[test]
    fn divisions_are_grouped_by_their_written_dividends_and_divisors() {
        let sys = resolved(
            "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}},
              accepts: {a: [[$div, h, 4], [$mod, h, 4], [$div, [$add, h, 0], 4], [$floor, h], [$div, h, 1], [$ceil, h],
                            [$div, h, w], [$div, k, 2], [$mod, h, k]]}}
instances: {i: {k: 2}}",
        )
        .system;
        let divisions: Vec<(String, Vec<String>)> = sys
            .divisions
            .iter()
            .map(|d| {
                (
                    d.at.to_string(),
                    d.terms
                        .iter()
                        .map(|t| sys.term(*t).at.to_string())
                        .collect(),
                )
            })
            .collect();
        let a = |i: usize| format!("accepts.a[{i}]");
        // [$div, h, 4] and [$mod, h, 4] share one division, as do [$floor, h]
        // and [$div, h, 1]; [$ceil, h] divides [$neg, h]; [$div, h, w] and
        // [$div, k, 2] are not opened; a parameter divisor is opened.
        assert_eq!(
            divisions,
            [
                (a(0), vec![a(0), a(1)]),
                (a(2), vec![a(2)]),
                (a(3), vec![a(3), a(4)]),
                (a(5), vec![a(5)]),
                (a(8), vec![a(8)]),
            ]
        );
        assert!(sys.divisions[3].negated && sys.divisions[3].divisor.is_none());
        assert_eq!(
            sys.divisions[0].defining_at.to_string(),
            "accepts.a[0].$div[0]"
        );
        for i in [6, 7] {
            assert_eq!(sys.writes(sys.accepts[0].dims[i].term), None);
        }
    }

    fn requirement_lines(
        sys: &System,
        list: &[Requirement],
    ) -> Vec<String> {
        list.iter()
            .map(|r| {
                let guards: Vec<String> = r.guards.iter().map(|g| sys.print_guard(g)).collect();
                format!(
                    "{} {} {} {:?}",
                    r.at,
                    sys.print_operand(r.operand),
                    r.membership,
                    guards
                )
            })
            .collect()
    }

    #[test]
    fn names() {
        assert_eq!(
            problems(
                "
contract:
  params: {k: {domain: int}}
  for_some: {h: {domain: int}, k: {domain: int}}
  let: {early: [$add, late, 1], late: [$mul, h, 2], self: [$add, self, 1]}
  rules: {loud: [$add, h, 1]}
  accepts: {a: [h, [$add, q, 1], [$mul, 2, [$lt, h, 3]], [$if, h, 1, 2]]}
  yields: {a: [h]}
instances: {i: {k: 1}}
"
            ),
            [
                "accepts.a[1].$add[0] unknown_name",
                "accepts.a[2].$mul[1] relation_position",
                "accepts.a[3].$if[0] relation_position",
                "for_some.k duplicate_name",
                "let.early.$add[0] let_order",
                "let.self.$add[0] let_order",
                "rules.loud relation_position",
                "yields.a duplicate_name",
            ]
        );
    }

    #[test]
    fn givens_are_checked() {
        assert_eq!(
            problems(
                "
contract:
  params: {k: {domain: int}}
  for_some: {h: {domain: int}}
  accepts: {a: [h, [$add, h, k]]}
  yields: {y: [[$mul, 2, h]]}
instances: {short: {}, extra: {k: 1, j: 2}}
invocations:
  lost: {instance: missing, shapes: {a: [1, 2]}}
  yielded: {instance: extra, shapes: {a: [1, 2], y: [2]}}
  narrow: {instance: extra, shapes: {a: [1]}}
  stray: {instance: extra, shapes: {a: [1, 2], b: [3]}}
  none: {shapes: {a: [1, 2]}}
  empty: {instance: extra}
"
            ),
            [
                "$case.invocations.empty given_mismatch",
                "$case.invocations.lost.instance unknown_name",
                "$case.invocations.narrow.shapes.a given_mismatch",
                "$case.invocations.none given_mismatch",
                "$case.invocations.stray.shapes.b unknown_name",
                "$case.invocations.yielded.shapes.y given_mismatch",
            ]
        );
        assert_eq!(
            problems("contract: {params: {k: {domain: int}}, for_some: {}, yields: {y: [k]}}"),
            ["$case.instances given_mismatch"]
        );
        assert_eq!(
            problems(
                "contract: {for_some: {}, yields: {y: [1]}}\ninstances: {}\ninvocations: {v: {instance: i}}"
            ),
            [
                "$case.instances given_mismatch",
                "$case.invocations.v.instance unknown_name"
            ]
        );
    }

    #[test]
    fn an_instance_has_its_own_problems() {
        let case = read_case(
            "
contract:
  params: {k: {domain: int}, tile: {domain: int}}
  for_some: {}
  yields: {y: [k, tile]}
instances:
  ok: {tile: 4, k: 2}
  short: {k: 2}
  typo: {k: 2, tlie: 4}
  word: {k: two}
invocations: {v: {instance: short}}
",
        )
        .unwrap();
        let resolved = resolve_case(&case).unwrap();
        let got: Vec<String> = resolved
            .instances
            .unwrap()
            .into_iter()
            .map(|i| match i.values {
                Ok(values) => format!("{} {values:?}", i.name),
                Err(ps) => {
                    let ps: Vec<String> =
                        ps.iter().map(|p| format!("{} {}", p.at, p.code)).collect();
                    format!("{} {}", i.name, ps.join(", "))
                }
            })
            .collect();
        assert_eq!(
            got,
            [
                format!("ok {:?}", [Rat::from(2), Rat::from(4)]),
                "short $case.instances.short given_mismatch".into(),
                "typo $case.instances.typo given_mismatch, $case.instances.typo.tlie given_mismatch"
                    .into(),
                // Read's problems alone: resolve doesn't look further.
                "word $case.instances.word.k not_a_number".into(),
            ]
        );
        assert_eq!(resolved.invocations[0].instance, Some(1));
    }

    #[test]
    fn constant_operands_and_guards() {
        assert_eq!(
            problems(
                "
contract:
  for_some: {h: {domain: rat}}
  let: {none: [$sub, 3, 3], odd: {be: [$ratio, 3, 2], domain: int}}
  accepts: {a: [[$ratio, h, [$sub, 2, 2]], [$ratio, h, none], [$add, h, [$if, [$lt, 1, 0], [$ratio, 1, 0], 2]]]}
  yields: {y: [0, [$ratio, 1, [$ratio, 1, 0]]]}
"
            ),
            [
                "accepts.a[0].$ratio[1] operand_domain",
                "accepts.a[1].$ratio[1] operand_domain",
                "let.odd operand_domain",
                "yields.y[0] operand_domain",
                "yields.y[1].$ratio[1].$ratio[1] operand_domain",
            ]
        );
    }

    #[test]
    fn requirements_are_classified_with_their_guards() {
        let r = resolved(
            "
contract:
  params: {t: {domain: rat}, k: {domain: rat}}
  for_some: {h: {domain: int}}
  let: {s: {be: [$ratio, h, 2], domain: int}, p: [$ratio, 1, t]}
  requires: {d: {term: [$ratio, 1, h], when: [[$gt, t, 0]], domain: rat}}
  accepts: {a: [h]}
  yields: {y: [[$if, [$lt, k, 0], [$ratio, 1, t], [$pow, t, k]], [$if, [$gt, t, 0], [$ratio, 1, t], 0], h, [$if, [$gt, 1, 0], [$ratio, 2, h], 1]]}
instances: {i: {t: 1, k: 1}}
",
        );
        let sys = &r.system;
        assert_eq!(
            requirement_lines(sys, &sys.implied),
            [
                "let.p.$ratio[1] t {domain: rat, ne: 0} []",
                "yields.y[0] [$if, [$lt, k, 0], [$ratio, 1, t], [$pow, t, k]] {domain: int, ge: 1} []",
                "yields.y[0].$if[1].$ratio[1] t {domain: rat, ne: 0} [\"[$lt, k, 0]\"]",
                "yields.y[0].$if[2].$pow[0] t {domain: rat, ne: 0} [\"[$ge, k, 0]\", \"[$lt, k, 0]\"]",
                "yields.y[0].$if[2].$pow[1] k {domain: int} [\"[$ge, k, 0]\"]",
                "yields.y[1] [$if, [$gt, t, 0], [$ratio, 1, t], 0] {domain: int, ge: 1} []",
                "yields.y[1].$if[1].$ratio[1] t {domain: rat, ne: 0} [\"[$gt, t, 0]\"]",
            ]
        );
        assert_eq!(
            requirement_lines(sys, &sys.call),
            [
                "let.s s {domain: int} []",
                "requires.d.term.$ratio[1] h {domain: rat, ne: 0} [\"[$gt, t, 0]\"]",
                "yields.y[2] h {domain: int, ge: 1} []",
                "yields.y[3] [$if, [$gt, 1, 0], [$ratio, 2, h], 1] {domain: int, ge: 1} []",
                "yields.y[3].$if[1].$ratio[1] h {domain: rat, ne: 0} []",
            ]
        );
    }

    #[test]
    fn rules_over_constants_alone_that_fail_never_hold() {
        assert_eq!(
            problems(
                "
contract:
  for_some: {c: {domain: int}}
  let: {two: [$add, 1, 1]}
  rules: {fails: [$eq, 1, 2], holds: [$lt, 1, two], reads: [$eq, c, 2]}
  requires:
    half: {term: [$ratio, 3, 2], domain: int}
    guarded: {term: [$ratio, 3, 2], domain: int, when: [[$gt, two, 3]]}
    whole: {term: [$ratio, 4, two], domain: int}
    under: {term: [$ratio, 3, 2], domain: int, when: [[$gt, two, 1]]}
  accepts: {a: [c]}
"
            ),
            [
                "requires.half never_holds",
                "requires.under never_holds",
                "rules.fails never_holds",
            ]
        );
    }

    #[test]
    fn a_failed_requirement_inside_a_constant_rule_is_the_one_reported() {
        assert_eq!(
            problems(
                "
contract:
  for_some: {c: {domain: int}}
  let: {s: {be: [$ratio, 3, 2], domain: int}}
  rules: {zero: [$eq, [$ratio, 1, 0], 2], sym: [$eq, s, 2]}
  requires: {inside: {term: [$ratio, 1, 0], domain: int}}
  accepts: {a: [c]}
"
            ),
            [
                "let.s operand_domain",
                "requires.inside.term.$ratio[1] operand_domain",
                "rules.zero.$eq[0].$ratio[1] operand_domain",
            ]
        );
    }

    #[test]
    fn rules_over_constants_alone_that_hold_leave_the_system() {
        let r = resolved(
            "
contract:
  params: {t: {domain: int}}
  for_some: {h: {domain: int}}
  let: {c: [$mul, 2, 3]}
  rules: {pc: [$lt, 1, c], pr: [$eq, t, 7], cc: [$eq, c, 6], vr: [$eq, h, 1]}
  requires: {whole: {term: [$ratio, c, 2], domain: int}, nz: {term: t, domain: rat, ne: 0}}
  accepts: {a: [h]}
instances: {i: {t: 7}}
",
        );
        let rules: Vec<&str> = r.system.rules.iter().map(|r| r.name.as_str()).collect();
        assert_eq!(rules, ["pr", "vr"]);
        let requires: Vec<&str> = r.system.requires.iter().map(|d| d.name.as_str()).collect();
        assert_eq!(requires, ["nz"]);
    }

    #[test]
    fn constant_terms_past_the_bound() {
        assert_eq!(
            problems(
                "
contract:
  for_some: {h: {domain: int, ge: 1}}
  let:
    big: {be: [$pow, 9, [$pow, 9, 9]], domain: int}
    more: [$add, big, 1]
    tiny: [$ratio, 1, [$pow, 2, 53]]
  rules: {small: [$lt, big, 10]}
  requires:
    guarded: {term: [$mul, 4503599627370496, 2], when: [[$gt, 1, 0], [$lt, 2, 1]], domain: int}
    held: {term: [$mul, 4503599627370496, 2], when: [[$gt, 1, 0]], domain: int}
  accepts: {x: [h, [$add, h, [$if, [$lt, 1, 0], [$pow, 2, 60], 0]], [$add, h, [$if, [$lt, big, 1], [$pow, 2, 60], 0]]]}
  yields: {y: [[$mul, 4503599627370496, 2], [$if, [$gt, h, 1], [$pow, 2, 60], 1], [$add, 4503599627370496, 4503599627370495]]}
"
            ),
            [
                "let.big.be bound",
                "let.tiny.$ratio[1] bound",
                "requires.held.term bound",
                "yields.y[0] bound",
            ]
        );
    }

    #[test]
    fn bounds_are_classified_by_binding_time() {
        let r = resolved(
            "
contract:
  params: {t: {domain: int}}
  for_some: {h: {domain: int}}
  let: {p: [$mul, t, t]}
  accepts: {a: [h, [$add, h, [$if, [$gt, t, 0], [$pow, 2, 60], 1]], [$mul, h, [$if, [$gt, h, 0], [$pow, 2, t], 1]]]}
instances: {i: {t: 1}}
",
        );
        let sys = &r.system;
        let bounds: Vec<String> = sys
            .bounds
            .iter()
            .map(|b| {
                let guards: Vec<String> = b.guards.iter().map(|g| sys.print_guard(g)).collect();
                format!("{} {guards:?}", b.at)
            })
            .collect();
        assert_eq!(
            bounds,
            ["accepts.a[1].$add[1].$if[1] [\"[$gt, t, 0]\"]", "let.p []",]
        );
    }

    #[test]
    fn binding_times_follow_syms() {
        let r = resolved(
            "
contract:
  params: {t: {domain: int}}
  for_some: {h: {domain: int}}
  let: {c: [$mul, 2, 3], p: [$add, c, t], v: [$add, p, h]}
  rules: {pr: [$eq, p, 7], vr: [$eq, v, h]}
  accepts: {a: [h]}
instances: {i: {t: 1}}
",
        );
        let sys = &r.system;
        let bts: Vec<BindingTime> = sys.syms.iter().map(|s| sys.term(s.def).bt).collect();
        assert_eq!(
            bts,
            [
                BindingTime::Constant,
                BindingTime::Parameter,
                BindingTime::Call
            ]
        );
        let rule_bts: Vec<BindingTime> = sys.rules.iter().map(|r| r.bt).collect();
        assert_eq!(rule_bts, [BindingTime::Parameter, BindingTime::Call]);
    }
}
