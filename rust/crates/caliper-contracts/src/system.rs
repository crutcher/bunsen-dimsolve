//! The purified system: what resolve gives.
//!
//! Every written sub-expression is a [`Term`] in one arena, addressed by a
//! [`TermId`]: that is its implicit `$n` sym (`spec/stages.md`, resolve), and
//! the arena is the system of definitional equations. A term knows
//! its path, its kind and its [`BindingTime`]. Names are resolved to
//! [`NameRef`]s, `$if`'s short forms are written out, and every relation is in
//! a relation's place.
//!
//! The system also holds the operators' and the positions' [`Requirement`]s,
//! classified by binding time into the implied rules and the call requirements
//! of the complete template. The `$n` numbering (the term ids) is
//! this implementation's own: no result names one.

use std::fmt;

use crate::{
    expr::{
        Expr,
        Op,
        Rel,
    },
    membership::{
        Membership,
        Witness,
    },
    path::Path,
    rational::Rat,
};

/// A parameter's index in [`System::params`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ParamId(pub usize);

/// A variable's index in [`System::vars`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VarId(pub usize);

/// A sym's index in [`System::syms`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SymId(pub usize);

/// A term's index in [`System::terms`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TermId(pub usize);

/// An accepted shape's index in [`System::accepts`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ShapeId(pub usize);

/// An accepted dim: its shape, and its index in the shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DimRef {
    /// The accepted shape.
    pub shape: ShapeId,
    /// The dim's index.
    pub index: usize,
}

/// A rule's index in [`System::rules`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RuleId(pub usize);

/// An equation the determination may define an unknown from: an accepted dim,
/// whose given value is its expression's; an equality rule; or, from L3, an
/// opened division's defining equation, `e = c·k + m`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Equation {
    /// An accepted dim.
    Dim(DimRef),
    /// A rule; an equation only when its relation is `$eq`.
    Rule(RuleId),
    /// An opened division's defining equation: its dividend is its divisor
    /// times its quotient, plus its remainder.
    Defining(DivId),
}

/// An opened division's index in [`System::divisions`], which is in path order
/// of the divisions' first terms.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DivId(pub usize);

/// One of the two results of a division (`spec/levels.md`, L3): dividing `e`
/// by `c` gives a quotient `k` and a remainder `m`, with `e = c·k + m`, `k` an
/// integer and `0 ≤ m < c`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Part {
    /// The quotient: what `$div` and `$floor` give, and `$ceil` negated.
    Quotient,
    /// The remainder: what `$mod` gives.
    Remainder,
}

/// An unknown of the determination: a variable, or, from L3, an opened
/// division's quotient or remainder.
///
/// The order is the order a block lists its unknowns in: variables first,
/// then quotients and remainders by their division's path, a quotient before
/// the remainder of its division.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Unknown {
    /// A `for_some` variable.
    Var(VarId),
    /// An opened division's quotient or remainder.
    Part(DivId, Part),
}

/// An opened division (`spec/levels.md`, L3): the terms `$div`, `$mod`,
/// `$floor` and `$ceil` whose dividends are written the same, and whose
/// divisors are too, when the dividend reads a variable and the divisor reads
/// none. `[$floor, e]` is the division of `e` by 1, and `[$ceil, e]` the
/// negation of the quotient of `[$neg, e]` by 1.
#[derive(Clone, Debug, PartialEq)]
pub struct Division {
    /// The path of its first term in path order.
    pub at: Path,
    /// The path of its defining equation: its first term's first argument.
    pub defining_at: Path,
    /// Its first term's first argument: the dividend, or, when
    /// [`negated`](Division::negated), the dividend's negation.
    pub dividend: TermId,
    /// Whether the first term is a `$ceil`, whose dividend is the negation of
    /// its argument.
    pub negated: bool,
    /// The divisor, the first term's second argument; `None` for 1, the
    /// divisor of `$floor` and `$ceil`.
    pub divisor: Option<TermId>,
    /// Its terms, in path order.
    pub terms: Vec<TermId>,
}

/// What a term of an opened division gives: its division's quotient or
/// remainder, negated for a `$ceil`'s quotient.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Writes {
    /// The division.
    pub division: DivId,
    /// The part the term gives.
    pub part: Part,
    /// Whether the term is the part's negation: a `$ceil`.
    pub negated: bool,
}

/// The earliest point at which a node's value is known (`spec/stages.md`,
/// Binding times).
///
/// The order is the order of the stages, so a node's binding time is the
/// greatest of its inputs'.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BindingTime {
    /// Known from the text.
    Constant,
    /// Known once the template is instantiated.
    Parameter,
    /// Known on each invocation: the given dims, and the variables solved from
    /// them.
    Call,
}

impl BindingTime {
    /// Whether it is known by instantiation: constant or parameter.
    pub fn is_parameter_time(self) -> bool {
        self <= BindingTime::Parameter
    }
}

/// What a name refers to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NameRef {
    /// A parameter.
    Param(ParamId),
    /// A `for_some` variable.
    Var(VarId),
    /// A `let` sym.
    Sym(SymId),
}

/// A written sub-expression.
#[derive(Clone, Debug, PartialEq)]
pub struct Term {
    /// Its term path.
    pub at: Path,
    /// What it is.
    pub kind: TermKind,
    /// Its binding time.
    pub bt: BindingTime,
}

/// What a term is.
#[derive(Clone, Debug, PartialEq)]
pub enum TermKind {
    /// A number.
    Num(Rat),
    /// A name.
    Ref(NameRef),
    /// An operator other than `$if`, applied to its arguments.
    Op(Op, Vec<TermId>),
    /// `[$if, p, then, else]`, with its short forms written out.
    If(Relation, TermId, TermId),
}

/// A relation between two terms, in a relation's place: a rule, a guard of
/// `when`, or an `$if`'s condition.
#[derive(Clone, Debug, PartialEq)]
pub struct Relation {
    /// The relation's path.
    pub at: Path,
    /// Which relation.
    pub rel: Rel,
    /// Its left side.
    pub lhs: TermId,
    /// Its right side.
    pub rhs: TermId,
}

/// A parameter.
#[derive(Clone, Debug, PartialEq)]
pub struct Param {
    /// Its name.
    pub name: String,
    /// Its entry's path.
    pub at: Path,
    /// Its membership.
    pub membership: Membership,
}

/// A `for_some` variable.
#[derive(Clone, Debug, PartialEq)]
pub struct Variable {
    /// Its name.
    pub name: String,
    /// Its entry's path.
    pub at: Path,
    /// Its membership.
    pub membership: Membership,
    /// Whether its value is given back in a witness: as its entry writes it,
    /// or by default, public when it is named in a dim of `accepts` or
    /// `yields`, and internal otherwise (`spec/format.md`, Membership).
    pub witness: Witness,
}

/// A `let` sym.
#[derive(Clone, Debug, PartialEq)]
pub struct Sym {
    /// Its name.
    pub name: String,
    /// Its entry's path.
    pub at: Path,
    /// Its definition.
    pub def: TermId,
    /// Its declared membership.
    pub membership: Option<Membership>,
}

/// A dim: its path and its expression.
#[derive(Clone, Debug, PartialEq)]
pub struct Dim {
    /// The dim's path.
    pub at: Path,
    /// Its expression.
    pub term: TermId,
}

/// A shape: its name and its dims.
#[derive(Clone, Debug, PartialEq)]
pub struct Shape {
    /// Its name.
    pub name: String,
    /// Its entry's path.
    pub at: Path,
    /// Its dims.
    pub dims: Vec<Dim>,
}

/// A written rule.
#[derive(Clone, Debug, PartialEq)]
pub struct Rule {
    /// Its name.
    pub name: String,
    /// The relation that must hold, at the rule's path.
    pub relation: Relation,
    /// The latest binding time of what it reads.
    pub bt: BindingTime,
}

/// A declared requirement: a term in a membership, under guards.
#[derive(Clone, Debug, PartialEq)]
pub struct Declared {
    /// Its name.
    pub name: String,
    /// Its entry's path.
    pub at: Path,
    /// The term.
    pub term: TermId,
    /// Its guards, in order.
    pub when: Vec<Relation>,
    /// The membership.
    pub membership: Membership,
    /// The latest binding time of its term and guards.
    pub bt: BindingTime,
}

/// What a requirement is on: a term, or a sym's value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operand {
    /// A term: an operator's operand, or a yielded dim's expression.
    Term(TermId),
    /// A sym with a declared membership, on its name.
    Sym(SymId),
}

/// One side of a guard: a term, or the constant 0 of `$pow`'s base guard.
#[derive(Clone, Debug, PartialEq)]
pub enum GuardSide {
    /// A written term.
    Term(TermId),
    /// A constant.
    Const(Rat),
}

/// A guard: a relation under which a requirement's operand is evaluated.
#[derive(Clone, Debug, PartialEq)]
pub struct Guard {
    /// The relation, already negated for an else branch.
    pub rel: Rel,
    /// Its left side.
    pub lhs: GuardSide,
    /// Its right side.
    pub rhs: GuardSide,
}

/// A requirement: an operand that must be in a membership, wherever its guards
/// hold.
#[derive(Clone, Debug, PartialEq)]
pub struct Requirement {
    /// The operand's term path; for a position's requirement, the sym's entry
    /// or the yielded dim.
    pub at: Path,
    /// What it is on.
    pub operand: Operand,
    /// The membership it must be in.
    pub membership: Membership,
    /// Its guards, outermost first; constant guards that hold are left out.
    pub guards: Vec<Guard>,
    /// The latest binding time of its operand and guards.
    pub bt: BindingTime,
}

/// What gives a sealed node its value: the other side of the equation that
/// seals it (`spec/levels.md`, `latent`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SealSource {
    /// An accepted dim: its given value.
    Dim(DimRef),
    /// An equality rule: the value of its other side, a written term.
    Term(TermId),
    /// A defining equation (L3): its divisor times its quotient, plus its
    /// remainder.
    Defining(DivId),
}

/// A node sealed over internal variables (`spec/levels.md`, `latent`): a sym
/// or a term that reads, among the unknowns not bound, only internal
/// variables, bound by an equation that has it alone on one side. What reads
/// it reads the other side's value: its definition is not evaluated, and the
/// unknowns it reads are read by nothing through it
/// ([`System::unknowns_read`]).
#[derive(Clone, Debug, PartialEq)]
pub struct Seal {
    /// The node, as a requirement's operand: a sym, or a term.
    pub node: Operand,
    /// The node's path: the sym's `let` entry, or the term's path.
    pub at: Path,
    /// The term that takes the sealed value: the term itself, or the sym's
    /// definition.
    pub term: TermId,
    /// The equation that seals it.
    pub equation: Equation,
    /// What gives it its value.
    pub source: SealSource,
    /// The round that seals it.
    pub round: usize,
    /// Its existence condition, once its case's determination decides it: a
    /// requirement at the node's path, with no guards, of parameter time (an
    /// implied rule) or of call time (a call requirement).
    pub existence: Option<Requirement>,
}

/// A parameter-time term whose bound is checked at instantiate, under its
/// guards (`spec/stages.md`, Values past the bound).
#[derive(Clone, Debug, PartialEq)]
pub struct BoundCheck {
    /// The term's path.
    pub at: Path,
    /// The term.
    pub term: TermId,
    /// Its guards, outermost first; constant guards that hold are left out.
    pub guards: Vec<Guard>,
}

/// The purified system of a valid contract.
#[derive(Clone, Debug, PartialEq)]
pub struct System {
    /// The parameters, as written.
    pub params: Vec<Param>,
    /// The variables, as written.
    pub vars: Vec<Variable>,
    /// The syms, in `let` order.
    pub syms: Vec<Sym>,
    /// Every written sub-expression.
    pub terms: Vec<Term>,
    /// The accepted shapes.
    pub accepts: Vec<Shape>,
    /// The yielded shapes.
    pub yields: Vec<Shape>,
    /// The written rules, in written order, but those over constants alone:
    /// resolve checks those itself, and they are checked nowhere else.
    pub rules: Vec<Rule>,
    /// The declared requirements, in written order, but those over constants
    /// alone, as for [`rules`](System::rules).
    pub requires: Vec<Declared>,
    /// The implied rules: requirements over parameters, checked at instantiate,
    /// in path order.
    pub implied: Vec<Requirement>,
    /// The call requirements, checked at invoke, in path order.
    pub call: Vec<Requirement>,
    /// The terms whose bound is checked at instantiate: those whose latest
    /// binding time with their guards is parameter time, in path order. A
    /// constant one is checked at resolve, and a call-time one as invoke
    /// evaluates it.
    pub bounds: Vec<BoundCheck>,
    /// The opened divisions, in path order of their first terms.
    pub divisions: Vec<Division>,
    /// What each term of an opened division gives, by term; `None` for every
    /// other term.
    pub writes: Vec<Option<Writes>>,
    /// The nodes sealed over internal variables (`latent`), in the order
    /// sealed: none in the system resolve gives, and those of its case in a
    /// case's system ([`crate::determine::Case::system`]).
    pub seals: Vec<Seal>,
}

impl System {
    /// A term.
    pub fn term(
        &self,
        id: TermId,
    ) -> &Term {
        &self.terms[id.0]
    }

    /// A name's text.
    pub fn name(
        &self,
        r: NameRef,
    ) -> &str {
        match r {
            NameRef::Param(p) => &self.params[p.0].name,
            NameRef::Var(v) => &self.vars[v.0].name,
            NameRef::Sym(s) => &self.syms[s.0].name,
        }
    }

    /// A term as an expression, as a result writes it: `$if` in its long
    /// form, and each sym by its name.
    pub fn expr(
        &self,
        id: TermId,
    ) -> Expr {
        match &self.term(id).kind {
            TermKind::Num(n) => Expr::Num(n.clone()),
            TermKind::Ref(r) => Expr::Name(self.name(*r).to_string()),
            TermKind::Op(op, args) => Expr::Op(*op, args.iter().map(|a| self.expr(*a)).collect()),
            TermKind::If(r, t, e) => Expr::Op(
                Op::If,
                vec![self.relation_expr(r), self.expr(*t), self.expr(*e)],
            ),
        }
    }

    /// A printer for a term: its written form (`spec/format.md`, Writing an
    /// expression), the [`Expr`] that [`System::expr`] gives, written.
    pub fn print(
        &self,
        id: TermId,
    ) -> Printed<'_> {
        Printed { system: self, id }
    }

    /// A requirement's operand as an expression: the term, or the sym's name.
    pub fn operand_expr(
        &self,
        operand: Operand,
    ) -> Expr {
        match operand {
            Operand::Term(t) => self.expr(t),
            Operand::Sym(s) => Expr::Name(self.syms[s.0].name.clone()),
        }
    }

    /// A requirement's operand, written.
    pub fn print_operand(
        &self,
        operand: Operand,
    ) -> String {
        self.operand_expr(operand).to_string()
    }

    /// A guard as an expression: a relation.
    pub fn guard_expr(
        &self,
        guard: &Guard,
    ) -> Expr {
        let side = |s: &GuardSide| match s {
            GuardSide::Term(t) => self.expr(*t),
            GuardSide::Const(c) => Expr::Num(c.clone()),
        };
        Expr::Rel(
            guard.rel,
            Box::new(side(&guard.lhs)),
            Box::new(side(&guard.rhs)),
        )
    }

    /// A guard, written.
    pub fn print_guard(
        &self,
        guard: &Guard,
    ) -> String {
        self.guard_expr(guard).to_string()
    }

    /// A relation as an expression.
    pub fn relation_expr(
        &self,
        r: &Relation,
    ) -> Expr {
        Expr::Rel(
            r.rel,
            Box::new(self.expr(r.lhs)),
            Box::new(self.expr(r.rhs)),
        )
    }

    /// A relation, written.
    pub fn print_relation(
        &self,
        r: &Relation,
    ) -> String {
        self.relation_expr(r).to_string()
    }

    /// The variable a term is, when it is a variable's name alone.
    pub fn lone_var(
        &self,
        id: TermId,
    ) -> Option<VarId> {
        match self.term(id).kind {
            TermKind::Ref(NameRef::Var(v)) => Some(v),
            _ => None,
        }
    }

    /// An equation's path: the dim's, the rule's, or a defining equation's.
    pub fn equation_at(
        &self,
        eq: Equation,
    ) -> &Path {
        match eq {
            Equation::Dim(d) => &self.accepts[d.shape.0].dims[d.index].at,
            Equation::Rule(r) => &self.rules[r.0].relation.at,
            Equation::Defining(d) => &self.divisions[d.0].defining_at,
        }
    }

    /// The written terms of an equation's sides: an accepted dim's expression
    /// alone, since its other side is a given value; a rule's two sides; or a
    /// defining equation's dividend, as its division writes it, since its
    /// other side is the quotient and the remainder.
    pub fn equation_terms(
        &self,
        eq: Equation,
    ) -> Vec<TermId> {
        match eq {
            Equation::Dim(d) => vec![self.accepts[d.shape.0].dims[d.index].term],
            Equation::Rule(r) => {
                let rel = &self.rules[r.0].relation;
                vec![rel.lhs, rel.rhs]
            }
            Equation::Defining(d) => vec![self.divisions[d.0].dividend],
        }
    }

    /// Every unknown an equation reads, through syms, in unknown order, each
    /// once ([`unknowns_read`](System::unknowns_read)): a defining equation
    /// reads its dividend's, and its quotient and remainder.
    ///
    /// ```
    /// use caliper_contracts::{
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
    ///     "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, [$div, h, 4], w]]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let k = Unknown::Part(DivId(0), Part::Quotient);
    /// let m = Unknown::Part(DivId(0), Part::Remainder);
    /// assert_eq!(sys.equation_unknowns(sys.equations()[0]), [Unknown::Var(VarId(1)), k]);
    /// assert_eq!(sys.equation_unknowns(Equation::Defining(DivId(0))), [Unknown::Var(VarId(0)), k, m]);
    /// ```
    pub fn equation_unknowns(
        &self,
        eq: Equation,
    ) -> Vec<Unknown> {
        let mut out: Vec<Unknown> = self
            .equation_terms(eq)
            .into_iter()
            .flat_map(|t| self.unknowns_read(t))
            .collect();
        if let Equation::Defining(d) = eq {
            out.push(Unknown::Part(d, Part::Quotient));
            out.push(Unknown::Part(d, Part::Remainder));
        }
        out.sort();
        out.dedup();
        out
    }

    /// What a term gives when it is a term of an opened division: its
    /// division's quotient or remainder.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     system::{
    ///         DivId,
    ///         Part,
    ///         Writes,
    ///     },
    /// };
    ///
    /// // [$ceil, h] is the negation of the quotient of [$neg, h] by 1, and
    /// // [$mod, [$neg, h], 1] is that division's remainder; [$div, h, w] is not
    /// // opened, since its divisor reads a variable.
    /// let case = read_case(
    ///     "contract: {for_some: {h: {domain: int}, w: {domain: int}},
    ///                 accepts: {a: [[$ceil, h], [$mod, [$neg, h], 1], [$div, h, w], w]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let dims: Vec<_> = sys.accepts[0]
    ///     .dims
    ///     .iter()
    ///     .map(|d| sys.writes(d.term))
    ///     .collect();
    /// assert_eq!(
    ///     dims,
    ///     [
    ///         Some(Writes {
    ///             division: DivId(0),
    ///             part: Part::Quotient,
    ///             negated: true
    ///         }),
    ///         Some(Writes {
    ///             division: DivId(0),
    ///             part: Part::Remainder,
    ///             negated: false
    ///         }),
    ///         None,
    ///         None,
    ///     ]
    /// );
    /// assert_eq!(sys.divisions.len(), 1);
    /// assert_eq!(sys.divisions[0].at.to_string(), "accepts.a[0]");
    /// ```
    pub fn writes(
        &self,
        id: TermId,
    ) -> Option<Writes> {
        self.writes.get(id.0).copied().flatten()
    }

    /// The defining equations of the opened divisions, in path order of their
    /// divisions.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     read::read_case,
    ///     resolve::resolve_case,
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {for_some: {h: {domain: int}}, accepts: {a: [[$mod, h, 4], [$div, h, 4], [$floor, [$ratio, h, 3]]]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let at: Vec<String> = sys
    ///     .defining_equations()
    ///     .into_iter()
    ///     .map(|e| sys.equation_at(e).to_string())
    ///     .collect();
    /// // Each at its division's first term's first argument.
    /// assert_eq!(at, ["accepts.a[0].$mod[0]", "accepts.a[2].$floor[0]"]);
    /// ```
    pub fn defining_equations(&self) -> Vec<Equation> {
        (0..self.divisions.len())
            .map(|d| Equation::Defining(DivId(d)))
            .collect()
    }

    /// Every unknown a term reads, counting through syms, as L3 reads it
    /// (`spec/levels.md`, L3, Opening): a term of an opened division reads its
    /// quotient or its remainder, not its dividend. A sealed node reads none
    /// (`spec/levels.md`, `latent`): what reads it reads its sealed value. In
    /// unknown order, each once.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     system::{
    ///         DivId,
    ///         Part,
    ///         Unknown,
    ///         VarId,
    ///     },
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {for_some: {h: {domain: int}}, accepts: {a: [[$add, [$mod, h, 4], h]]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// assert_eq!(
    ///     sys.unknowns_read(sys.accepts[0].dims[0].term),
    ///     [Unknown::Var(VarId(0)), Unknown::Part(DivId(0), Part::Remainder)]
    /// );
    /// // Read through its dividend, it reads h alone.
    /// assert_eq!(sys.vars_read(sys.accepts[0].dims[0].term), [VarId(0)]);
    /// ```
    pub fn unknowns_read(
        &self,
        id: TermId,
    ) -> Vec<Unknown> {
        let mut out = Vec::new();
        self.collect_unknowns(id, &mut out);
        out.sort();
        out.dedup();
        out
    }

    fn collect_unknowns(
        &self,
        id: TermId,
        out: &mut Vec<Unknown>,
    ) {
        if self.seal(id).is_some() {
            return;
        }
        if let Some(w) = self.writes(id) {
            out.push(Unknown::Part(w.division, w.part));
            return;
        }
        match &self.term(id).kind {
            TermKind::Num(_) | TermKind::Ref(NameRef::Param(_)) => {}
            TermKind::Ref(NameRef::Var(v)) => out.push(Unknown::Var(*v)),
            TermKind::Ref(NameRef::Sym(s)) => self.collect_unknowns(self.syms[s.0].def, out),
            TermKind::Op(_, args) => {
                for a in args {
                    self.collect_unknowns(*a, out);
                }
            }
            TermKind::If(r, t, e) => {
                for a in [r.lhs, r.rhs, *t, *e] {
                    self.collect_unknowns(a, out);
                }
            }
        }
    }

    /// How many times a term reads an unknown, as
    /// [`unknowns_read`](System::unknowns_read) reads: a sym counts its
    /// definition's reads each time it is named, and a term of an opened
    /// division counts once for its part.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     system::{
    ///         Unknown,
    ///         VarId,
    ///     },
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {for_some: {h: {domain: int}}, let: {s: [$mul, h, 2]}, accepts: {a: [[$add, s, h, [$div, h, 2]]]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// assert_eq!(sys.occurrences(sys.accepts[0].dims[0].term, Unknown::Var(VarId(0))), 2);
    /// ```
    pub fn occurrences(
        &self,
        id: TermId,
        u: Unknown,
    ) -> usize {
        if self.seal(id).is_some() {
            return 0;
        }
        if let Some(w) = self.writes(id) {
            return usize::from(u == Unknown::Part(w.division, w.part));
        }
        match &self.term(id).kind {
            TermKind::Num(_) | TermKind::Ref(NameRef::Param(_)) => 0,
            TermKind::Ref(NameRef::Var(x)) => usize::from(u == Unknown::Var(*x)),
            TermKind::Ref(NameRef::Sym(s)) => self.occurrences(self.syms[s.0].def, u),
            TermKind::Op(_, args) => args.iter().map(|a| self.occurrences(*a, u)).sum(),
            TermKind::If(r, t, e) => [r.lhs, r.rhs, *t, *e]
                .iter()
                .map(|a| self.occurrences(*a, u))
                .sum(),
        }
    }

    /// The written equations of the system, in path order: every accepted dim,
    /// and every rule whose relation is `$eq`. A comparison rule is a check,
    /// never an equation. The defining equations, which join them from L3, are
    /// [`defining_equations`](System::defining_equations).
    ///
    /// ```
    /// use caliper_contracts::{
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     system::{
    ///         Unknown,
    ///         VarId,
    ///     },
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {for_some: {h: {domain: int}, w: {domain: int}}, rules: {r: [$eq, w, [$mul, 2, h]], c: [$lt, h, w]},
    ///                 accepts: {x: [h, h], a: [w]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let eqs = sys.equations();
    /// let at: Vec<String> = eqs.iter().map(|e| sys.equation_at(*e).to_string()).collect();
    /// assert_eq!(at, ["accepts.a[0]", "accepts.x[0]", "accepts.x[1]", "rules.r"]);
    /// assert_eq!(sys.equation_terms(eqs[3]).len(), 2);
    /// assert_eq!(sys.equation_unknowns(eqs[3]), [Unknown::Var(VarId(0)), Unknown::Var(VarId(1))]);
    /// ```
    pub fn equations(&self) -> Vec<Equation> {
        let dims = self.accepts.iter().enumerate().flat_map(|(s, shape)| {
            (0..shape.dims.len()).map(move |index| {
                Equation::Dim(DimRef {
                    shape: ShapeId(s),
                    index,
                })
            })
        });
        let rules = (0..self.rules.len())
            .filter(|r| self.rules[*r].relation.rel == Rel::Eq)
            .map(|r| Equation::Rule(RuleId(r)));
        let mut out: Vec<Equation> = dims.chain(rules).collect();
        out.sort_by(|a, b| self.equation_at(*a).cmp(self.equation_at(*b)));
        out
    }

    /// The term a term stands for, through syms: a sym's name stands for its
    /// definition, followed until the term is not a sym's name.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     read::read_case,
    ///     resolve::resolve_case,
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {for_some: {h: {domain: int}}, let: {s: [$mul, h, 2], t: s}, accepts: {a: [t]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let dim = sys.accepts[0].dims[0].term;
    /// assert_eq!(sys.print(sys.through_syms(dim)).to_string(), "[$mul, h, 2]");
    /// ```
    pub fn through_syms(
        &self,
        id: TermId,
    ) -> TermId {
        let mut id = id;
        while let TermKind::Ref(NameRef::Sym(s)) = self.term(id).kind {
            id = self.syms[s.0].def;
        }
        id
    }

    /// Every variable a term reads, directly or through syms, in variable
    /// order, each once: a term of an opened division reads its dividend's, as
    /// forward evaluation reads them, and a sealed node none.
    pub fn vars_read(
        &self,
        id: TermId,
    ) -> Vec<VarId> {
        let mut out = Vec::new();
        self.collect_vars(id, &mut out);
        out.sort();
        out.dedup();
        out
    }

    fn collect_vars(
        &self,
        id: TermId,
        out: &mut Vec<VarId>,
    ) {
        if self.seal(id).is_some() {
            return;
        }
        match &self.term(id).kind {
            TermKind::Num(_) => {}
            TermKind::Ref(NameRef::Var(v)) => out.push(*v),
            TermKind::Ref(NameRef::Param(_)) => {}
            TermKind::Ref(NameRef::Sym(s)) => self.collect_vars(self.syms[s.0].def, out),
            TermKind::Op(_, args) => {
                for a in args {
                    self.collect_vars(*a, out);
                }
            }
            TermKind::If(r, t, e) => {
                for a in [r.lhs, r.rhs, *t, *e] {
                    self.collect_vars(a, out);
                }
            }
        }
    }

    /// The seal of a term that takes a sealed value: a sealed term, or a
    /// sealed sym's definition (`spec/levels.md`, `latent`).
    pub fn seal(
        &self,
        id: TermId,
    ) -> Option<&Seal> {
        self.seals.iter().find(|s| s.term == id)
    }

    /// The system with one more node sealed.
    pub fn with_seal(
        &self,
        seal: Seal,
    ) -> System {
        let mut sys = self.clone();
        sys.seals.push(seal);
        sys
    }

    /// Every unknown a sealed node's definition reads, as
    /// [`unknowns_read`](System::unknowns_read) reads it were the node not
    /// sealed: what the node is over. Another node sealed inside it still
    /// reads none.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     system::{
    ///         DimRef,
    ///         Equation,
    ///         Operand,
    ///         Seal,
    ///         SealSource,
    ///         ShapeId,
    ///         SymId,
    ///         Unknown,
    ///         VarId,
    ///     },
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {for_some: {gh: {domain: int_ge_1}, gw: {domain: int_ge_1}},
    ///                 let: {tokens: [$mul, gh, gw]}, accepts: {t: [tokens]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let dim = DimRef {
    ///     shape: ShapeId(0),
    ///     index: 0,
    /// };
    /// let def = sys.syms[0].def;
    /// let sealed = sys.with_seal(Seal {
    ///     node: Operand::Sym(SymId(0)),
    ///     at: sys.syms[0].at.clone(),
    ///     term: def,
    ///     equation: Equation::Dim(dim),
    ///     source: SealSource::Dim(dim),
    ///     round: 1,
    ///     existence: None,
    /// });
    /// let t = sys.accepts[0].dims[0].term;
    /// assert_eq!(sys.unknowns_read(t).len(), 2);
    /// assert!(sealed.unknowns_read(t).is_empty());
    /// assert_eq!(
    ///     sealed.unknowns_beneath(def),
    ///     [Unknown::Var(VarId(0)), Unknown::Var(VarId(1))]
    /// );
    /// ```
    pub fn unknowns_beneath(
        &self,
        id: TermId,
    ) -> Vec<Unknown> {
        let mut out = Vec::new();
        match &self.term(id).kind {
            TermKind::Num(_) | TermKind::Ref(NameRef::Param(_)) => {}
            TermKind::Ref(NameRef::Var(v)) => out.push(Unknown::Var(*v)),
            TermKind::Ref(NameRef::Sym(s)) => self.collect_unknowns(self.syms[s.0].def, &mut out),
            TermKind::Op(_, args) => {
                for a in args {
                    self.collect_unknowns(*a, &mut out);
                }
            }
            TermKind::If(r, t, e) => {
                for a in [r.lhs, r.rhs, *t, *e] {
                    self.collect_unknowns(a, &mut out);
                }
            }
        }
        out.sort();
        out.dedup();
        out
    }

    /// The system in which one term is another, as a split makes a piecewise
    /// term one of its pieces (`spec/levels.md`, L4): every reference to `from`
    /// refers to `to` instead. A reference is an operator's argument, an
    /// `$if`'s condition side or branch, a sym's definition, a dim's
    /// expression, a rule's side, a declared requirement's term or guard, a
    /// requirement's operand or guard, a bound's term or guard, and a
    /// division's dividend or divisor. `from` itself is left in place, and no
    /// longer read.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     read::read_case,
    ///     resolve::resolve_case,
    /// };
    ///
    /// let case = read_case("contract: {for_some: {h: {domain: int}}, accepts: {x: [[$add, [$max, h, 1], 2]]}}").unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let dim = sys.accepts[0].dims[0].term;
    /// let max = sys.terms.iter().position(|t| t.at.to_string() == "accepts.x[0].$add[0]").unwrap();
    /// let h = sys.terms.iter().position(|t| t.at.to_string() == "accepts.x[0].$add[0].$max[0]").unwrap();
    /// let case_sys = sys.replaced(caliper_contracts::system::TermId(max), caliper_contracts::system::TermId(h));
    /// assert_eq!(case_sys.print(dim).to_string(), "[$add, h, 2]");
    /// assert_eq!(sys.print(dim).to_string(), "[$add, [$max, h, 1], 2]");
    /// ```
    pub fn replaced(
        &self,
        from: TermId,
        to: TermId,
    ) -> System {
        let mut sys = self.clone();
        let swap = |t: &mut TermId| {
            if *t == from {
                *t = to;
            }
        };
        let swap_relation = |r: &mut Relation| {
            swap(&mut r.lhs);
            swap(&mut r.rhs);
        };
        let swap_guard = |g: &mut Guard| {
            for side in [&mut g.lhs, &mut g.rhs] {
                if let GuardSide::Term(t) = side {
                    swap(t);
                }
            }
        };
        let swap_requirement = |r: &mut Requirement| {
            if let Operand::Term(t) = &mut r.operand {
                swap(t);
            }
            r.guards.iter_mut().for_each(swap_guard);
        };
        for term in &mut sys.terms {
            match &mut term.kind {
                TermKind::Num(_) | TermKind::Ref(_) => {}
                TermKind::Op(_, args) => args.iter_mut().for_each(swap),
                TermKind::If(r, a, b) => {
                    swap_relation(r);
                    swap(a);
                    swap(b);
                }
            }
        }
        for s in &mut sys.syms {
            swap(&mut s.def);
        }
        for shape in sys.accepts.iter_mut().chain(sys.yields.iter_mut()) {
            for d in &mut shape.dims {
                swap(&mut d.term);
            }
        }
        for r in &mut sys.rules {
            swap_relation(&mut r.relation);
        }
        for d in &mut sys.requires {
            swap(&mut d.term);
            d.when.iter_mut().for_each(swap_relation);
        }
        sys.implied.iter_mut().for_each(swap_requirement);
        sys.call.iter_mut().for_each(swap_requirement);
        for b in &mut sys.bounds {
            swap(&mut b.term);
            b.guards.iter_mut().for_each(swap_guard);
        }
        for d in &mut sys.divisions {
            swap(&mut d.dividend);
            if let Some(c) = &mut d.divisor {
                swap(c);
            }
        }
        sys
    }

    /// The system with one more term, at the end of the arena: its id.
    /// A term added so is no division's.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     expr::Op,
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     system::{
    ///         Term,
    ///         TermKind,
    ///     },
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {for_some: {h: {domain: int}}, accepts: {x: [h]}}",
    /// )
    /// .unwrap();
    /// let mut sys = resolve_case(&case).unwrap().system;
    /// let h = sys.accepts[0].dims[0].term;
    /// let at = sys.terms[h.0].at.clone();
    /// let bt = sys.terms[h.0].bt;
    /// let neg = sys.push_term(Term {
    ///     at,
    ///     kind: TermKind::Op(Op::Neg, vec![h]),
    ///     bt,
    /// });
    /// assert_eq!(sys.print(neg).to_string(), "[$neg, h]");
    /// ```
    pub fn push_term(
        &mut self,
        term: Term,
    ) -> TermId {
        self.writes.resize(self.terms.len(), None);
        self.terms.push(term);
        self.writes.push(None);
        TermId(self.terms.len() - 1)
    }

    /// Every term in a term's tree, through syms' definitions too, each once.
    pub fn subterms(
        &self,
        id: TermId,
    ) -> Vec<TermId> {
        let mut out = Vec::new();
        self.collect_terms(id, &mut out);
        out.sort();
        out.dedup();
        out
    }

    fn collect_terms(
        &self,
        id: TermId,
        out: &mut Vec<TermId>,
    ) {
        out.push(id);
        match &self.term(id).kind {
            TermKind::Num(_)
            | TermKind::Ref(NameRef::Var(_))
            | TermKind::Ref(NameRef::Param(_)) => {}
            TermKind::Ref(NameRef::Sym(s)) => self.collect_terms(self.syms[s.0].def, out),
            TermKind::Op(_, args) => {
                for a in args {
                    self.collect_terms(*a, out);
                }
            }
            TermKind::If(r, t, e) => {
                for a in [r.lhs, r.rhs, *t, *e] {
                    self.collect_terms(a, out);
                }
            }
        }
    }
}

/// A term's written form; see [`System::print`].
pub struct Printed<'s> {
    system: &'s System,
    id: TermId,
}

impl fmt::Display for Printed<'_> {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        write!(f, "{}", self.system.expr(self.id))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        read::read_case,
        resolve::resolve_case,
    };

    #[test]
    fn printing_writes_if_in_full_and_reads_through_syms() {
        let sys = resolve_case(
            &read_case(
                "contract: {for_some: {h: {domain: int}, w: {domain: int}}, let: {s: [$mul, 2, w]},
                 accepts: {a: [h, w]}, yields: {y: [[$add, [$if, [$lt, h, 6/4]], s]]}}",
            )
            .unwrap(),
        )
        .unwrap()
        .system;
        let y = sys.yields[0].dims[0].term;
        assert_eq!(
            sys.print(y).to_string(),
            r#"[$add, [$if, [$lt, h, "3/2"], 1, 0], s]"#
        );
        let names: Vec<&str> = sys
            .vars_read(y)
            .iter()
            .map(|v| sys.vars[v.0].name.as_str())
            .collect();
        assert_eq!(names, ["h", "w"]);
        assert_eq!(sys.lone_var(sys.accepts[0].dims[1].term), Some(VarId(1)));
        assert_eq!(sys.lone_var(y), None);
    }
}
