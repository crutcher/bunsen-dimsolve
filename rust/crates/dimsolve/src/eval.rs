//! Forward evaluation, with taint.
//!
//! An [`Evaluator`] computes the value of each term of a [`System`] from the
//! values it reads, as forward evaluation does (`spec/levels.md`, One meaning):
//! `if` evaluates only the branch its condition takes, and an operator whose
//! operand is outside the membership the operator puts on it has no value. Each
//! value is a [`Val`]: a value, or none, and whether it is **tainted**, which
//! is whether it reads a failure (`spec/stages.md`, invoke). Each failed check
//! is kept as a [`Failure`], marked reported when every value it reads is
//! clean: on the boundary.
//!
//! Resolve evaluates constant terms with it, instantiate parameter-time terms,
//! and invoke everything, with the values of the accepted dims and the
//! variables' definitions as its [`CallInputs`].

use crate::{
    membership::Membership,
    path::Path,
    rational::Rat,
    sexp::Op,
    system::{
        DimRef,
        Guard,
        GuardSide,
        NameRef,
        Operand,
        ParamId,
        Relation,
        RuleId,
        SymId,
        System,
        TermId,
        TermKind,
        VarId,
    },
};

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
}

impl Check {
    /// The check's name, as a result writes it.
    pub fn name(self) -> &'static str {
        match self {
            Check::Membership => "membership",
            Check::Equality => "equality",
            Check::Rule => "rule",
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

/// Which equation defines a variable, in the reference determination.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum VarDef {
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
}

/// What a call gives an evaluator: the given dims, and each variable's
/// definition.
#[derive(Clone, Copy, Debug)]
pub struct CallInputs<'a> {
    /// The given values of each accepted shape, by shape.
    pub givens: &'a [Vec<Rat>],
    /// Each variable's definition, by variable.
    pub defs: &'a [VarDef],
}

/// Evaluates terms forward, memoized, with taint.
///
/// ```
/// use dimsolve::{
///     eval::Evaluator,
///     read::read_case,
///     resolve::resolve_case,
/// };
///
/// let case = read_case(
///     "contract: {for_some: {}, let: {s: (/ 6 4)}, yields: {y: [(+ s 3/2)]}}",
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
    syms: Vec<Option<Val>>,
    vars: Vec<Option<Val>>,
    givens: Vec<Vec<Option<Val>>>,
    failures: Vec<Failure>,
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
            syms: vec![None; sys.syms.len()],
            vars: vec![None; sys.vars.len()],
            givens: sys
                .accepts
                .iter()
                .map(|s| vec![None; s.dims.len()])
                .collect(),
            failures: Vec::new(),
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

    /// The failures found so far, in the order found.
    pub fn failures(&self) -> &[Failure] {
        &self.failures
    }

    /// Records a failed check.
    pub fn fail(
        &mut self,
        check: Check,
        at: Path,
        value: Option<Rat>,
        reported: bool,
    ) {
        self.failures.push(Failure {
            check,
            at,
            value,
            reported,
        });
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

    /// A term's value.
    pub fn term(
        &mut self,
        id: TermId,
    ) -> Val {
        if let Some(v) = &self.terms[id.0] {
            return v.clone();
        }
        let v = self.compute(id);
        self.terms[id.0] = Some(v.clone());
        v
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
        if let Some(val) = &self.vars[v.0] {
            return val.clone();
        }
        if let Some(w) = self.witness {
            return Val::clean(w[v.0].clone());
        }
        let Some(call) = self.call else {
            return Val::none();
        };
        let val = match call.defs[v.0] {
            VarDef::Dim(dim) => self.given(dim),
            VarDef::Rule { rule, alone } => {
                let r = &self.sys.rules[rule.0].relation;
                let other = match alone {
                    Side::Lhs => r.rhs,
                    Side::Rhs => r.lhs,
                };
                self.term(other)
            }
        };
        let var = &self.sys.vars[v.0];
        let val = self.check_membership(val, &var.membership, &var.at);
        self.vars[v.0] = Some(val.clone());
        val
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
    ) -> Val {
        let sys = self.sys;
        match &sys.term(id).kind {
            TermKind::Num(n) => Val::clean(n.clone()),
            TermKind::Ref(NameRef::Param(p)) => self.param(*p),
            TermKind::Ref(NameRef::Var(v)) => self.var(*v),
            TermKind::Ref(NameRef::Sym(s)) => self.sym(*s),
            TermKind::If(r, t, e) => {
                let (holds, tainted) = self.relation(r);
                let branch = match holds {
                    Some(true) => self.term(*t),
                    Some(false) => self.term(*e),
                    None => return Val::none(),
                };
                Val {
                    value: branch.value,
                    tainted: branch.tainted || tainted,
                }
            }
            TermKind::Op(op, args) => self.apply(*op, args),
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
    ) -> Val {
        let vals: Vec<Val> = args.iter().map(|a| self.term(*a)).collect();
        let tainted = vals.iter().any(|v| v.tainted);
        // Each operand's requirement, checked when the operand has a value.
        let defined = match op {
            Op::Div => self.operand_ok(args[1], &vals[1], &Membership::rat_ne_0()),
            Op::Quot | Op::Rem => self.operand_ok(args[1], &vals[1], &Membership::rat_gt_0()),
            Op::Pow => {
                let exponent_ok = self.operand_ok(
                    args[1],
                    &vals[1],
                    &Membership::of(crate::membership::Domain::Int),
                );
                let negative = vals[1].value.as_ref().is_some_and(Rat::is_negative);
                // The base's requirement is guarded by `(< k 0)` alone, so it
                // applies whether or not the exponent is an integer.
                let base_ok =
                    !negative || self.operand_ok(args[0], &vals[0], &Membership::rat_ne_0());
                exponent_ok && base_ok
            }
            _ => true,
        };
        if !defined {
            return Val::none();
        }
        let Some(xs) = vals
            .into_iter()
            .map(|v| v.value)
            .collect::<Option<Vec<Rat>>>()
        else {
            return Val::none();
        };
        let value = match op {
            Op::Add => Some(xs.into_iter().fold(Rat::zero(), |a, b| a + b)),
            Op::Mul => Some(xs.into_iter().fold(Rat::one(), |a, b| a * b)),
            Op::Sub => Some(xs[0].clone() - xs[1].clone()),
            Op::Neg => Some(-xs[0].clone()),
            Op::Div => xs[0].checked_div(&xs[1]),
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
            Op::Pow => xs[0].checked_pow(&xs[1]),
            Op::If => None,
        };
        match value {
            Some(v) => Val {
                value: Some(v),
                tainted,
            },
            None => Val::none(),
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
            "contract: {params: {t: {domain: rat}}, for_some: {}, yields: {y: [(if (> t 0) (/ 1 t) 1)]}}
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
            "contract: {params: {t: {domain: rat}}, for_some: {}, yields: {y: [(+ 1 (/ 1 t)), (mod 3 t), (^ t -1)]}}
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
                "contract.yields.y[0]/1/1",
                "contract.yields.y[1]/1",
                "contract.yields.y[2]/0"
            ]
        );
        assert!(ev.failures().iter().all(|f| f.reported));
    }

    #[test]
    fn taint_follows_what_a_value_reads() {
        let sys = system(
            "contract: {for_some: {b: {domain: int, ge: 2}}, let: {s: {be: (+ b 1), domain: int, ge: 9}}, accepts: {x: [b]}}",
        );
        let givens = [vec![Rat::one()]];
        let defs = [VarDef::Dim(DimRef {
            shape: crate::system::ShapeId(0),
            index: 0,
        })];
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
                ("contract.for_some.b".to_string(), true),
                ("contract.let.s".to_string(), false)
            ]
        );
    }
}
