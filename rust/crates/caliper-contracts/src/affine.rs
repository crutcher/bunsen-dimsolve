//! Affine equations and their blocks, at L2 and L3.
//!
//! An equation is **affine** in the unbound unknowns when each occurs in it
//! only under `$add`, `$sub`, `$neg`, `$mul` with at most one factor that holds
//! an unbound unknown, and `$ratio` with none in its divisor, counting through
//! syms (`spec/levels.md`, L2). It is then `Σ cᵥ·v + d = 0`, its left side less
//! its right. [`affine_form`] writes an equation so, as an [`Affine`]: each
//! coefficient, and the rest `d`, a sum of [`Product`]s of terms that read no
//! unbound unknown, which forward evaluation gives values at the call.
//!
//! From L3 the unknowns include the opened divisions' quotients and remainders
//! ([`Unknown`]): a term of an opened division is its part, negated for a
//! `$ceil`, and a defining equation `e = c·k + m` is `e − c·k − m = 0`.
//!
//! [`Coefficients`] reads the same products as rational functions of the
//! parameters and bound variables they read, so that [`crate::poly::rank`] is
//! exact over them. A coefficient with no value as a rational function, such
//! as `1/(k − k)`, makes its equation not affine. [`basis`] keeps each
//! equation, in path order, that raises the rank: the first basis. A [`Block`]
//! is a set of equations that binds its unknowns together, with its
//! determinacy: the stage of its determinant, as a rational function, and
//! whether it is a **block condition**.

use std::collections::{
    BTreeMap,
    BTreeSet,
};

use num_bigint::BigInt;
use num_integer::Integer;

use crate::{
    eval::Evaluator,
    expr::{
        Expr,
        Op,
        Rel,
    },
    poly::{
        RatFunc,
        Symbol,
        determinant,
        rank,
    },
    rational::{
        EXPONENT_LIMIT,
        Rat,
    },
    system::{
        BindingTime,
        DimRef,
        DivId,
        Equation,
        NameRef,
        Part,
        System,
        TermId,
        TermKind,
        Unknown,
    },
};

/// A product of terms that read no unbound unknown: a constant scale, times
/// each factor and each bound part, over each divisor.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Product {
    /// The constant scale: the signs, the numbers among the factors, and the
    /// reciprocals of the numbers among the divisors.
    pub scale: Rat,
    /// The factors, evaluated forward.
    pub factors: Vec<TermId>,
    /// The bound quotients and remainders it is a multiple of, which no
    /// written term gives: those of a defining equation's other side.
    pub parts: Vec<(DivId, Part)>,
    /// The divisors, evaluated forward, each nonzero by its operator's
    /// requirement.
    pub divisors: Vec<TermId>,
}

impl Product {
    fn times(
        &self,
        k: &Rat,
    ) -> Product {
        Product {
            scale: self.scale.clone() * k.clone(),
            ..self.clone()
        }
    }

    /// The terms it reads, but its parts.
    pub fn terms(&self) -> impl Iterator<Item = TermId> + '_ {
        self.factors.iter().chain(&self.divisors).copied()
    }

    fn one() -> Product {
        Product {
            scale: Rat::one(),
            factors: vec![],
            parts: vec![],
            divisors: vec![],
        }
    }
}

/// An affine equation, `Σ cᵥ·v + d = 0`: its left side less its right, or an
/// accepted dim's expression less its given value.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Affine {
    /// Each unbound unknown it reads, in unknown order, with its coefficient:
    /// the sum of its products, one for each occurrence.
    pub coefficients: Vec<(Unknown, Vec<Product>)>,
    /// The rest, but the given value: the sum of its products.
    pub rest: Vec<Product>,
    /// The accepted dim whose given value is subtracted, for an accepted dim.
    pub given: Option<DimRef>,
    /// The divisor of each `$ratio` whose dividend holds an unbound variable,
    /// in term order: the operands of the requirements the block checks itself,
    /// since forward evaluation never applies those divisions.
    pub divisors: Vec<TermId>,
}

impl Affine {
    /// An unknown's coefficient: its products, none when it doesn't occur.
    pub fn coefficient(
        &self,
        v: Unknown,
    ) -> &[Product] {
        self.coefficients
            .iter()
            .find(|(w, _)| *w == v)
            .map_or(&[], |(_, ps)| ps.as_slice())
    }
}

/// Writes an equation as an affine form in the unbound unknowns, when it is
/// affine in them: when it is written so, and each coefficient has a value as
/// a rational function.
///
/// ```
/// use caliper_contracts::{
///     affine::affine_form,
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
///     "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}},
///                 accepts: {a: [[$add, h, [$mul, k, w], h], [$mul, h, w], [$ratio, 3, h]]}}\ninstances: {}",
/// )
/// .unwrap();
/// let sys = resolve_case(&case).unwrap().system;
/// let eqs = sys.equations();
/// let (h, w) = (Unknown::Var(VarId(0)), Unknown::Var(VarId(1)));
/// let unbound = |_: Unknown| true;
/// let a0 = affine_form(&sys, eqs[0], unbound).unwrap();
/// // h twice, with scale 1 each; w once, times k.
/// assert_eq!(a0.coefficient(h).len(), 2);
/// assert_eq!(a0.coefficient(w)[0].factors.len(), 1);
/// assert!(a0.given.is_some());
/// // A product of unknowns, and an unknown in a divisor, are not affine.
/// assert!(affine_form(&sys, eqs[1], unbound).is_none());
/// assert!(affine_form(&sys, eqs[2], unbound).is_none());
/// // With w bound, the product is affine in h.
/// assert!(affine_form(&sys, eqs[1], |v| v == h).is_some());
///
/// // A defining equation, [$mul, 2, h] = 4·k + m.
/// let case = read_case("contract: {for_some: {h: {domain: int}}, accepts: {a: [[$ceil, [$ratio, [$mul, 2, h], 4]]]}}").unwrap();
/// let sys = resolve_case(&case).unwrap().system;
/// let f = affine_form(&sys, Equation::Defining(DivId(0)), |_| true).unwrap();
/// let k = Unknown::Part(DivId(0), Part::Quotient);
/// assert_eq!(f.coefficients.len(), 3);
/// assert_eq!(f.coefficient(k)[0].scale, (-1).into());
///
/// // w's coefficient, 1/(k - k), has no value.
/// let case = read_case(
///     "contract: {params: {k: {domain: int}}, for_some: {h: {domain: rat}, w: {domain: rat}},
///                 accepts: {a: [[$add, h, [$ratio, w, [$sub, k, k]]]]}}\ninstances: {}",
/// )
/// .unwrap();
/// let sys = resolve_case(&case).unwrap().system;
/// assert!(affine_form(&sys, sys.equations()[0], unbound).is_none());
/// ```
pub fn affine_form(
    sys: &System,
    equation: Equation,
    unbound: impl Fn(Unknown) -> bool,
) -> Option<Affine> {
    let mut form = Form {
        sys,
        unbound: &unbound,
        coefficients: BTreeMap::new(),
        rest: Vec::new(),
        divisors: Vec::new(),
    };
    let one = Product::one();
    let given = match equation {
        Equation::Dim(d) => {
            form.decompose(sys.accepts[d.shape.0].dims[d.index].term, one)?;
            Some(d)
        }
        Equation::Rule(r) => {
            let rel = &sys.rules[r.0].relation;
            if rel.rel != Rel::Eq {
                return None;
            }
            form.decompose(rel.lhs, one.clone())?;
            form.decompose(rel.rhs, one.times(&-Rat::one()))?;
            None
        }
        Equation::Defining(d) => {
            let division = &sys.divisions[d.0];
            let sign = if division.negated {
                -Rat::one()
            } else {
                Rat::one()
            };
            form.decompose(division.dividend, one.times(&sign))?;
            // Less the divisor times the quotient, less the remainder.
            let mut times_c = one.times(&-Rat::one());
            if let Some(c) = division.divisor {
                match &sys.term(sys.through_syms(c)).kind {
                    TermKind::Num(n) => times_c.scale = times_c.scale * n.clone(),
                    _ => times_c.factors.push(c),
                }
            }
            form.part(d, Part::Quotient, times_c);
            form.part(d, Part::Remainder, one.times(&-Rat::one()));
            None
        }
    };
    let mut divisors = form.divisors;
    divisors.sort();
    divisors.dedup();
    let mut c = Coefficients::new(sys);
    if form.coefficients.values().any(|ps| c.sum(ps).is_none()) {
        return None;
    }
    Some(Affine {
        coefficients: form.coefficients.into_iter().collect(),
        rest: form.rest,
        given,
        divisors,
    })
}

struct Form<'a, F> {
    sys: &'a System,
    unbound: &'a F,
    coefficients: BTreeMap<Unknown, Vec<Product>>,
    rest: Vec<Product>,
    divisors: Vec<TermId>,
}

impl<F: Fn(Unknown) -> bool> Form<'_, F> {
    fn holds_unbound(
        &self,
        t: TermId,
    ) -> bool {
        self.sys.unknowns_read(t).into_iter().any(self.unbound)
    }

    /// Adds a quotient or a remainder, times `outer`, that no written term
    /// gives: to its coefficient when it is unbound, and to the rest when not.
    fn part(
        &mut self,
        d: DivId,
        part: Part,
        mut outer: Product,
    ) {
        if (self.unbound)(Unknown::Part(d, part)) {
            self.coefficients
                .entry(Unknown::Part(d, part))
                .or_default()
                .push(outer);
        } else if !outer.scale.is_zero() {
            outer.parts.push((d, part));
            self.rest.push(outer);
        }
    }

    /// Adds `t`, times `outer`, to the form; `None` when it is not affine.
    fn decompose(
        &mut self,
        t: TermId,
        outer: Product,
    ) -> Option<()> {
        let sys = self.sys;
        if !self.holds_unbound(t) {
            let mut p = outer;
            match &sys.term(sys.through_syms(t)).kind {
                TermKind::Num(n) => p.scale = p.scale * n.clone(),
                _ => p.factors.push(t),
            }
            if !p.scale.is_zero() {
                self.rest.push(p);
            }
            return Some(());
        }
        let node = sys.through_syms(t);
        if let Some(w) = sys.writes(node) {
            let outer = if w.negated {
                outer.times(&-Rat::one())
            } else {
                outer
            };
            self.coefficients
                .entry(Unknown::Part(w.division, w.part))
                .or_default()
                .push(outer);
            return Some(());
        }
        match &sys.term(node).kind {
            TermKind::Ref(NameRef::Var(v)) => {
                self.coefficients
                    .entry(Unknown::Var(*v))
                    .or_default()
                    .push(outer);
                Some(())
            }
            TermKind::Op(Op::Add, args) => {
                for a in args {
                    self.decompose(*a, outer.clone())?;
                }
                Some(())
            }
            TermKind::Op(Op::Sub, args) => {
                self.decompose(args[0], outer.clone())?;
                self.decompose(args[1], outer.times(&-Rat::one()))
            }
            TermKind::Op(Op::Neg, args) => self.decompose(args[0], outer.times(&-Rat::one())),
            TermKind::Op(Op::Mul, args) => {
                let holding: Vec<TermId> = args
                    .iter()
                    .copied()
                    .filter(|a| self.holds_unbound(*a))
                    .collect();
                let [inner] = holding[..] else {
                    return None;
                };
                let mut p = outer;
                for a in args.iter().copied().filter(|a| *a != inner) {
                    match &sys.term(sys.through_syms(a)).kind {
                        TermKind::Num(n) => p.scale = p.scale * n.clone(),
                        _ => p.factors.push(a),
                    }
                }
                self.decompose(inner, p)
            }
            TermKind::Op(Op::Ratio, args) => {
                let (dividend, divisor) = (args[0], args[1]);
                if self.holds_unbound(divisor) {
                    return None;
                }
                let mut p = outer;
                match &sys.term(sys.through_syms(divisor)).kind {
                    TermKind::Num(n) => p.scale = p.scale.checked_div(n)?,
                    _ => {
                        p.divisors.push(divisor);
                        self.divisors.push(divisor);
                    }
                }
                self.decompose(dividend, p)
            }
            _ => None,
        }
    }
}

/// The exponent a power with the constant integer exponent `e` has in a
/// coefficient (`spec/levels.md`, L5, Coefficients): `e` itself, within the
/// bound's exponent limit ([`EXPONENT_LIMIT`]) in magnitude; past it, 1 when
/// `e` is odd and 2 when it is even, whatever its sign. A power past the limit
/// is bounded only where its base is 0, 1 or −1, and there the reduced power
/// is its value.
///
/// ```
/// use caliper_contracts::affine::reduced_exponent;
/// use num_bigint::BigInt;
///
/// assert_eq!(reduced_exponent(&BigInt::from(52)), 52);
/// assert_eq!(reduced_exponent(&BigInt::from(-3)), -3);
/// assert_eq!(reduced_exponent(&BigInt::from(70)), 2);
/// assert_eq!(reduced_exponent(&BigInt::from(-71)), 1);
/// ```
pub fn reduced_exponent(e: &BigInt) -> i32 {
    match i32::try_from(e) {
        Ok(n) if n.unsigned_abs() <= EXPONENT_LIMIT => n,
        _ if e.is_odd() => 1,
        _ => 2,
    }
}

/// Coefficients and terms as rational functions of the parameters and bound
/// unknowns they read (`spec/levels.md`, L2, Rank).
///
/// A constant term is its value, and so, under parameter values
/// ([`Coefficients::with_params`]), is a term known at instantiate. A
/// parameter, a bound variable, and the quotient or remainder that a term of
/// an opened division gives (negated for a `$ceil`), is a symbol. Through
/// `$add`, `$sub`, `$neg`, `$mul` and `$ratio` a term is the rational function
/// of its arguments, and through `$pow` with a constant integer exponent the
/// power of its base (`spec/levels.md`, L5, Coefficients). A power whose
/// exponent `e` is past the bound's exponent limit in magnitude
/// ([`EXPONENT_LIMIT`]) is its base when `e` is odd, and its base squared when
/// `e` is even, whatever `e`'s sign: the power's value wherever it is bounded.
/// Any other term is an atom, one symbol for every term written the same,
/// through syms: a power with another exponent, and every other operator. A
/// term has no value as a rational function when a value it reads has none,
/// when it divides by 0 as a rational function, or when it raises 0 to a
/// negative power.
///
/// ```
/// use caliper_contracts::{
///     affine::Coefficients,
///     read::read_case,
///     resolve::resolve_case,
/// };
///
/// let case = read_case(
///     "contract: {params: {t: {domain: int}, k: {domain: int}}, for_some: {},
///                 yields: {y: [[$pow, t, 2], [$mul, t, t], [$pow, t, k], [$pow, t, k], [$max, t, k]]}}\ninstances: {}",
/// )
/// .unwrap();
/// let sys = resolve_case(&case).unwrap().system;
/// let mut c = Coefficients::new(&sys);
/// let y: Vec<_> = sys.yields[0]
///     .dims
///     .iter()
///     .map(|d| c.term(d.term).unwrap())
///     .collect();
/// assert!(y[0].sub(&y[1]).is_zero());
/// assert!(y[2].sub(&y[3]).is_zero());
/// assert!(!y[2].sub(&y[0]).is_zero());
/// assert_eq!(y[4].as_constant(), None);
/// ```
pub struct Coefficients<'a> {
    sys: &'a System,
    values: Evaluator<'a>,
    known: BindingTime,
    atoms: BTreeMap<String, BindingTime>,
}

impl<'a> Coefficients<'a> {
    /// A reader of a system's terms, where only constants have values.
    pub fn new(sys: &'a System) -> Coefficients<'a> {
        Coefficients {
            sys,
            values: Evaluator::constant(sys),
            known: BindingTime::Constant,
            atoms: BTreeMap::new(),
        }
    }

    /// A reader of a system's terms under parameter values: every term known
    /// at instantiate is its value, and only bound variables, and atoms that
    /// read them, are symbols.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     affine::Coefficients,
    ///     rational::Rat,
    ///     read::read_case,
    ///     resolve::resolve_case,
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {params: {k: {domain: int}}, for_some: {n: {domain: int}},
    ///                 yields: {y: [[$add, k, [$mul, n, 2]], [$max, k, 3]]}}\ninstances: {}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let params = [Rat::from(5)];
    /// let mut c = Coefficients::with_params(&sys, &params);
    /// let y: Vec<_> = sys.yields[0]
    ///     .dims
    ///     .iter()
    ///     .map(|d| c.term(d.term).unwrap())
    ///     .collect();
    /// assert_eq!(y[0].as_constant(), None);
    /// assert_eq!(y[1].as_constant(), Some(Rat::from(5)));
    /// ```
    pub fn with_params(
        sys: &'a System,
        params: &'a [Rat],
    ) -> Coefficients<'a> {
        Coefficients {
            sys,
            values: Evaluator::with_params(sys, params),
            known: BindingTime::Parameter,
            atoms: BTreeMap::new(),
        }
    }

    /// An atom: a term, by its written form through syms.
    fn atom(
        &mut self,
        t: TermId,
    ) -> RatFunc {
        let name = expanded(self.sys, t);
        self.atoms.insert(name.clone(), self.sys.term(t).bt);
        RatFunc::symbol(Symbol::Atom(name))
    }

    /// The binding time of a symbol: a parameter's, a variable's, or that of
    /// the terms an atom names.
    pub fn stage(
        &self,
        s: &Symbol,
    ) -> BindingTime {
        match s {
            Symbol::Param(_) => BindingTime::Parameter,
            Symbol::Var(_) | Symbol::Part(..) => BindingTime::Call,
            Symbol::Atom(name) => self.atoms.get(name).copied().unwrap_or(BindingTime::Call),
        }
    }

    /// A term that reads no unbound variable, as a rational function; `None`
    /// when it has no value as one.
    pub fn term(
        &mut self,
        t: TermId,
    ) -> Option<RatFunc> {
        let sys = self.sys;
        let t = sys.through_syms(t);
        if sys.term(t).bt <= self.known {
            return self.values.term(t).value.map(RatFunc::constant);
        }
        if let Some(w) = sys.writes(t) {
            let part = RatFunc::symbol(Symbol::Part(w.division, w.part));
            return Some(if w.negated { part.neg() } else { part });
        }
        // A sealed node takes its value from the equation that seals it, at
        // the call: an atom of its own, whose definition is not read.
        if let Some(seal) = sys.seal(t) {
            let name = format!("sealed {}", seal.at);
            self.atoms.insert(name.clone(), BindingTime::Call);
            return Some(RatFunc::symbol(Symbol::Atom(name)));
        }
        Some(match &sys.term(t).kind {
            TermKind::Num(n) => RatFunc::constant(n.clone()),
            TermKind::Ref(NameRef::Param(p)) => RatFunc::symbol(Symbol::Param(*p)),
            TermKind::Ref(NameRef::Var(v)) => RatFunc::symbol(Symbol::Var(*v)),
            TermKind::Op(Op::Add, args) => {
                let mut acc = RatFunc::constant(Rat::zero());
                for a in args {
                    acc = acc.add(&self.term(*a)?);
                }
                acc
            }
            TermKind::Op(Op::Sub, args) => self.term(args[0])?.sub(&self.term(args[1])?),
            TermKind::Op(Op::Neg, args) => self.term(args[0])?.neg(),
            TermKind::Op(Op::Mul, args) => {
                let mut acc = RatFunc::constant(Rat::one());
                for a in args {
                    acc = acc.mul(&self.term(*a)?);
                }
                acc
            }
            TermKind::Op(Op::Ratio, args) => self.term(args[0])?.div(&self.term(args[1])?)?,
            TermKind::Op(Op::Pow, args) => {
                let exponent = (sys.term(args[1]).bt <= self.known)
                    .then(|| self.values.term(args[1]).value)
                    .flatten()
                    .and_then(|e| e.to_integer());
                match exponent {
                    Some(e) => self.term(args[0])?.pow(reduced_exponent(&e))?,
                    None => self.atom(t),
                }
            }
            _ => self.atom(t),
        })
    }

    /// A coefficient, or a rest: the sum of its products; `None` when one has
    /// no value as a rational function.
    pub fn sum(
        &mut self,
        products: &[Product],
    ) -> Option<RatFunc> {
        let mut acc = RatFunc::constant(Rat::zero());
        for p in products {
            let mut x = RatFunc::constant(p.scale.clone());
            for f in &p.factors {
                x = x.mul(&self.term(*f)?);
            }
            for (d, part) in &p.parts {
                x = x.mul(&RatFunc::symbol(Symbol::Part(*d, *part)));
            }
            for d in &p.divisors {
                x = x.div(&self.term(*d)?)?;
            }
            acc = acc.add(&x);
        }
        Some(acc)
    }

    /// The rows of a set of affine forms over unknowns: each form's
    /// coefficients, in the order of the unknowns; `None` when one has no
    /// value as a rational function.
    pub fn rows(
        &mut self,
        forms: &[&Affine],
        unknowns: &[Unknown],
    ) -> Option<Vec<Vec<RatFunc>>> {
        forms
            .iter()
            .map(|f| {
                unknowns
                    .iter()
                    .map(|v| self.sum(f.coefficient(*v)))
                    .collect()
            })
            .collect()
    }
}

/// A term's written form, through syms: each sym's name is its definition.
fn expanded(
    sys: &System,
    t: TermId,
) -> String {
    expanded_expr(sys, t).to_string()
}

fn expanded_expr(
    sys: &System,
    t: TermId,
) -> Expr {
    let t = sys.through_syms(t);
    match &sys.term(t).kind {
        TermKind::Num(n) => Expr::Num(n.clone()),
        TermKind::Ref(r) => Expr::Name(sys.name(*r).to_string()),
        TermKind::Op(op, args) => {
            Expr::Op(*op, args.iter().map(|a| expanded_expr(sys, *a)).collect())
        }
        TermKind::If(r, a, b) => Expr::Op(
            Op::If,
            vec![
                Expr::Rel(
                    r.rel,
                    Box::new(expanded_expr(sys, r.lhs)),
                    Box::new(expanded_expr(sys, r.rhs)),
                ),
                expanded_expr(sys, *a),
                expanded_expr(sys, *b),
            ],
        ),
    }
}

/// The first basis of affine forms over unknowns: in order, each that raises
/// the rank of those kept before it. By index.
///
/// ```
/// use caliper_contracts::{
///     affine::{
///         Coefficients,
///         affine_form,
///         basis,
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
///     "contract: {for_some: {h: {domain: int}, w: {domain: int}, z: {domain: int}},
///                 accepts: {a: [[$add, h, w, z], [$mul, 2, [$add, h, w, z]], [$sub, h, w]]}}",
/// )
/// .unwrap();
/// let sys = resolve_case(&case).unwrap().system;
/// let forms: Vec<_> = sys.equations().into_iter().map(|e| affine_form(&sys, e, |_| true).unwrap()).collect();
/// let forms: Vec<_> = forms.iter().collect();
/// let unknowns = [Unknown::Var(VarId(0)), Unknown::Var(VarId(1)), Unknown::Var(VarId(2))];
/// assert_eq!(basis(&mut Coefficients::new(&sys), &forms, &unknowns), [0, 2]);
/// ```
pub fn basis(
    c: &mut Coefficients<'_>,
    forms: &[&Affine],
    unknowns: &[Unknown],
) -> Vec<usize> {
    let rows = c
        .rows(forms, unknowns)
        .expect("an affine form's coefficients have values");
    let mut kept: Vec<usize> = Vec::new();
    for i in 0..rows.len() {
        let mut candidate: Vec<Vec<RatFunc>> = kept.iter().map(|k| rows[*k].clone()).collect();
        candidate.push(rows[i].clone());
        if rank(&candidate) > kept.len() {
            kept.push(i);
        }
    }
    kept
}

/// A block of equations that binds its unknowns together, solved by exact
/// elimination (`spec/levels.md`, L2).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Block {
    /// Its equations, in path order.
    pub equations: Vec<Equation>,
    /// Its unknowns, in unknown order.
    pub unknowns: Vec<Unknown>,
    /// Each equation's affine form, in the order of [`equations`](Block::equations).
    pub forms: Vec<Affine>,
    /// The stage at which whether it is singular is decided: that of its
    /// determinant, as a reduced rational function. Constant when it is a
    /// constant, and otherwise the latest binding time of what its numerator
    /// reads.
    pub stage: BindingTime,
    /// Whether it is a block condition: its stage is the parameters'.
    pub condition: bool,
}

impl Block {
    /// A block of equations, with their affine forms, over its unknowns: its
    /// stage, and whether it is a block condition. A coefficient written with
    /// a variable bound at the call, but which is the same whatever its value,
    /// such as `[$add, k, [$sub, n, n]]`, is known at instantiate.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     affine::{
    ///         Block,
    ///         affine_form,
    ///     },
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     system::{
    ///         BindingTime,
    ///         Unknown,
    ///         VarId,
    ///     },
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}},
    ///                 accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w], [$add, h, [$mul, k, w]], w]}}\ninstances: {}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let eqs = sys.equations();
    /// let form = |i: usize| affine_form(&sys, eqs[i], |_| true).unwrap();
    /// let hw = [Unknown::Var(VarId(0)), Unknown::Var(VarId(1))];
    /// // Singular where k is -1: a block condition.
    /// let b = Block::new(&sys, vec![(eqs[0], form(0)), (eqs[1], form(1))], hw.to_vec());
    /// assert_eq!(b.stage, BindingTime::Parameter);
    /// assert!(b.condition);
    /// // Its determinant is 1, whatever k is: no condition.
    /// let b = Block::new(&sys, vec![(eqs[2], form(2)), (eqs[3], form(3))], hw.to_vec());
    /// assert_eq!(b.stage, BindingTime::Constant);
    /// assert!(!b.condition);
    /// ```
    pub fn new(
        sys: &System,
        mut equations: Vec<(Equation, Affine)>,
        mut unknowns: Vec<Unknown>,
    ) -> Block {
        equations.sort_by(|a, b| sys.equation_at(a.0).cmp(sys.equation_at(b.0)));
        unknowns.sort();
        let (equations, forms): (Vec<Equation>, Vec<Affine>) = equations.into_iter().unzip();
        let mut c = Coefficients::new(sys);
        let rows = c
            .rows(&forms.iter().collect::<Vec<_>>(), &unknowns)
            .expect("an affine form's coefficients have values");
        let det = determinant(&rows).reduced();
        let stage = if det.as_constant().is_some() {
            BindingTime::Constant
        } else {
            let reads: BTreeSet<Symbol> = det.numerator().symbols();
            reads
                .iter()
                .map(|s| c.stage(s))
                .fold(BindingTime::Constant, BindingTime::max)
        };
        let condition = stage == BindingTime::Parameter;
        Block {
            equations,
            unknowns,
            forms,
            stage,
            condition,
        }
    }

    /// The unknowns its equations read, but for its own: each that occurs in
    /// one, counting through syms, whatever its coefficient
    /// (`spec/levels.md`, L2). In unknown order.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     affine::{
    ///         Block,
    ///         affine_form,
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
    ///     "contract: {for_some: {n: {domain: int}, s: {domain: rat}, t: {domain: rat}},
    ///                 accepts: {p: [[$add, s, [$mul, [$sub, n, 5], t]], [$sub, s, t], n]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let eqs = sys.equations();
    /// let unbound = |v: Unknown| v != Unknown::Var(VarId(0));
    /// let b = Block::new(
    ///     &sys,
    ///     (0..2).map(|i| (eqs[i], affine_form(&sys, eqs[i], unbound).unwrap())).collect(),
    ///     vec![Unknown::Var(VarId(1)), Unknown::Var(VarId(2))],
    /// );
    /// assert_eq!(b.reads(&sys), [Unknown::Var(VarId(0))]);
    ///
    /// // A variable with a coefficient of 0 is read.
    /// let case = read_case(
    ///     "contract: {for_some: {h: {domain: int}, w: {domain: int}},
    ///                 accepts: {a: [[$add, w, [$mul, 0, h], 1]]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let eq = sys.equations()[0];
    /// let b = Block::new(&sys, vec![(eq, affine_form(&sys, eq, |_| true).unwrap())], vec![Unknown::Var(VarId(1))]);
    /// assert_eq!(b.reads(&sys), [Unknown::Var(VarId(0))]);
    /// ```
    pub fn reads(
        &self,
        sys: &System,
    ) -> Vec<Unknown> {
        let mut out: Vec<Unknown> = self
            .equations
            .iter()
            .flat_map(|e| sys.equation_unknowns(*e))
            .filter(|v| !self.unknowns.contains(v))
            .collect();
        out.sort();
        out.dedup();
        out
    }

    /// The paths of its equations, in path order.
    pub fn paths(
        &self,
        sys: &System,
    ) -> Vec<crate::path::Path> {
        self.equations
            .iter()
            .map(|e| sys.equation_at(*e).clone())
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        read::read_case,
        resolve::resolve_case,
        system::VarId,
    };

    fn system(text: &str) -> System {
        resolve_case(&read_case(text).unwrap()).unwrap().system
    }

    fn forms(
        sys: &System,
        unbound: impl Fn(Unknown) -> bool + Copy,
    ) -> Vec<Option<Affine>> {
        sys.equations()
            .into_iter()
            .map(|e| affine_form(sys, e, unbound))
            .collect()
    }

    #[test]
    fn a_power_past_the_exponent_limit_is_its_base_or_its_square() {
        let sys = system(
            "contract: {params: {k: {domain: int}}, for_some: {}, yields: {y: [[$pow, k, 70], [$pow, k, -71], [$pow, k, 52], [$pow, k, -2], [$pow, k, 53]]}}
instances: {i: {k: 1}}",
        );
        let mut c = Coefficients::new(&sys);
        let k = RatFunc::symbol(Symbol::Param(crate::system::ParamId(0)));
        let got: Vec<RatFunc> = sys.yields[0]
            .dims
            .iter()
            .map(|d| c.term(d.term).unwrap())
            .collect();
        assert_eq!(
            got,
            [
                k.pow(2).unwrap(),
                k.clone(),
                k.pow(52).unwrap(),
                k.pow(-2).unwrap(),
                k.clone()
            ]
        );
    }

    proptest::proptest! {
        /// The reduction of a power in a coefficient is exact where the power
        /// is bounded: for every base and integer exponent, a bounded power
        /// is its base to the reduced exponent.
        #[test]
        fn the_power_reduction_is_exact_where_bounded(
            n in -6i64..7,
            d in 1i64..4,
            e in proptest::prop_oneof![-60i64..61, proptest::num::i64::ANY],
        ) {
            let base = Rat::ratio(BigInt::from(n), BigInt::from(d)).unwrap();
            let exponent = BigInt::from(e);
            if let Some(Ok(value)) = base.bounded_pow(&Rat::from(e)) {
                let reduced = reduced_exponent(&exponent);
                let expected = RatFunc::constant(base.clone()).pow(reduced).unwrap();
                proptest::prop_assert_eq!(expected.as_constant(), Some(value));
            }
        }
    }

    #[test]
    fn affinity_by_operator() {
        let sys = system(
            "contract: {for_some: {h: {domain: rat}, w: {domain: rat}, b: {domain: rat}},
              let: {s: [$mul, 2, h]},
              accepts: {a: [[$add, h, [$neg, w], [$sub, 3, h]], [$mul, 3, [$add, h, w], 2], [$ratio, [$add, h, w], b], [$ratio, b, h], [$mul, h, w],
                            [$max, h, 1], [$pow, h, 2], [$mul, s, w], [$add, s, s], [$div, h, 2]]}}",
        );
        let unbound = |v: Unknown| v != Unknown::Var(VarId(2));
        let affine: Vec<bool> = forms(&sys, unbound).iter().map(Option::is_some).collect();
        // Path order: a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8],
        // a[9]. [$div, h, 2] reads its quotient, not h: an unknown, of
        // coefficient 1.
        assert_eq!(
            affine,
            [
                true, true, true, false, false, false, false, false, true, true
            ]
        );
        // With w bound, the product is affine in h, and so is s times w.
        let affine: Vec<bool> = forms(&sys, |v| v == Unknown::Var(VarId(0)))
            .iter()
            .map(Option::is_some)
            .collect();
        assert_eq!(
            affine,
            [
                true, true, true, false, true, false, false, true, true, true
            ]
        );
    }

    #[test]
    fn coefficients_sum_over_occurrences() {
        let sys = system(
            "contract: {params: {k: {domain: int}}, for_some: {h: {domain: rat}, w: {domain: rat}},
              let: {s: [$mul, k, h]},
              rules: {r: [$eq, [$add, s, h], [$sub, w, [$mul, 2, h]]]},
              yields: {y: [1]}}
instances: {}",
        );
        let f = forms(&sys, |_| true).remove(0).unwrap();
        let mut c = Coefficients::new(&sys);
        // (k + 1)·h - w + 2h: h's coefficient is k + 3, w's is -1.
        let k = RatFunc::symbol(Symbol::Param(crate::system::ParamId(0)));
        let three = RatFunc::constant(Rat::from(3));
        assert!(
            c.sum(f.coefficient(Unknown::Var(VarId(0))))
                .unwrap()
                .sub(&k)
                .sub(&three)
                .is_zero()
        );
        assert_eq!(
            c.sum(f.coefficient(Unknown::Var(VarId(1))))
                .unwrap()
                .as_constant(),
            Some(Rat::from(-1))
        );
        assert!(f.given.is_none());
        assert!(f.rest.is_empty());
    }

    #[test]
    fn a_divisor_in_a_coefficient_is_recorded() {
        let sys = system(
            "contract: {for_some: {d: {domain: rat}, t: {domain: rat}}, accepts: {a: [[$add, t, [$ratio, t, d]], [$add, d, 1]]}}",
        );
        let f = affine_form(&sys, sys.equations()[0], |v| v == Unknown::Var(VarId(1))).unwrap();
        assert_eq!(f.divisors.len(), 1);
        assert_eq!(
            sys.term(f.divisors[0]).at.to_string(),
            "accepts.a[0].$add[1].$ratio[1]"
        );
        let mut c = Coefficients::new(&sys);
        // 1 + 1/d is not 0, nor a constant.
        let coef = c.sum(f.coefficient(Unknown::Var(VarId(1)))).unwrap();
        assert!(!coef.is_zero());
        assert_eq!(coef.as_constant(), None);
    }

    #[test]
    fn rank_is_exact_not_structural() {
        let sys = system(
            "contract: {params: {k: {domain: int}}, for_some: {h: {domain: rat}, w: {domain: rat}},
              accepts: {a: [[$add, [$mul, k, h], w], [$add, [$mul, k, k, h], [$mul, k, w]], [$sub, h, w], [$mul, [$sub, k, k], h], [$add, h, w]]}}
instances: {}",
        );
        let fs: Vec<Affine> = forms(&sys, |_| true).into_iter().flatten().collect();
        let fs: Vec<&Affine> = fs.iter().collect();
        let mut c = Coefficients::new(&sys);
        // a[1] is k times a[0]; a[3] is 0; a[4] adds nothing once a[2] is in.
        assert_eq!(
            basis(
                &mut c,
                &fs,
                &[Unknown::Var(VarId(0)), Unknown::Var(VarId(1))]
            ),
            [0, 2]
        );
        // In another order the basis differs, and the rank doesn't.
        let rev: Vec<&Affine> = fs.iter().rev().copied().collect();
        assert_eq!(
            basis(
                &mut c,
                &rev,
                &[Unknown::Var(VarId(0)), Unknown::Var(VarId(1))]
            ),
            [0, 2]
        );
        let mixed: Vec<&Affine> = [fs[1], fs[4], fs[0]].into();
        assert_eq!(
            basis(
                &mut c,
                &mixed,
                &[Unknown::Var(VarId(0)), Unknown::Var(VarId(1))]
            ),
            [0, 1]
        );
    }

    #[test]
    fn determinacy_by_binding_time() {
        let sys = system(
            "contract: {params: {k: {domain: int}}, for_some: {n: {domain: int}, h: {domain: rat}, w: {domain: rat}},
              accepts: {a: [[$add, h, w], [$sub, h, w], [$add, h, [$mul, k, w]], [$add, h, [$mul, n, w]], n]}}
instances: {}",
        );
        let eqs = sys.equations();
        let unbound = |v: Unknown| v != Unknown::Var(VarId(0));
        let block = |i: usize, j: usize| {
            Block::new(
                &sys,
                [i, j]
                    .into_iter()
                    .map(|e| (eqs[e], affine_form(&sys, eqs[e], unbound).unwrap()))
                    .collect(),
                vec![Unknown::Var(VarId(1)), Unknown::Var(VarId(2))],
            )
        };
        let constant = block(0, 1);
        assert_eq!(
            (constant.stage, constant.condition),
            (BindingTime::Constant, false)
        );
        let parameter = block(1, 2);
        assert_eq!(
            (parameter.stage, parameter.condition),
            (BindingTime::Parameter, true)
        );
        let call = block(1, 3);
        assert_eq!((call.stage, call.condition), (BindingTime::Call, false));
        assert_eq!(call.reads(&sys), [Unknown::Var(VarId(0))]);
    }

    #[test]
    fn a_block_s_stage_is_its_determinant_s() {
        // Each block is {a[0], a[i]} over h and w; a[0] is h - w.
        let sys = system(
            "contract: {params: {k: {domain: int}},
              for_some: {n: {domain: int}, h: {domain: rat}, w: {domain: rat}},
              accepts: {a: [[$sub, h, w], [$add, h, [$mul, [$add, k, [$sub, n, n]], w]], [$add, h, [$mul, [$ratio, [$mul, k, n], n], w]],
                            [$add, [$mul, n, h], [$mul, n, w]], [$add, h, [$mul, [$ratio, 1, n], w]], [$add, h, [$mul, [$max, k, n], w]],
                            [$add, h, [$mul, [$max, k, 2], w]], n]}}
instances: {}",
        );
        let eqs = sys.equations();
        let unbound = |v: Unknown| v != Unknown::Var(VarId(0));
        let stage = |i: usize| {
            let b = Block::new(
                &sys,
                [0, i]
                    .into_iter()
                    .map(|e| (eqs[e], affine_form(&sys, eqs[e], unbound).unwrap()))
                    .collect(),
                vec![Unknown::Var(VarId(1)), Unknown::Var(VarId(2))],
            );
            (b.stage, b.condition)
        };
        // det = -1 - k: k + n - n and k·n/n are k.
        assert_eq!(stage(1), (BindingTime::Parameter, true));
        assert_eq!(stage(2), (BindingTime::Parameter, true));
        // det = -2n: decided at the call.
        assert_eq!(stage(3), (BindingTime::Call, false));
        // det = -1 - 1/n = -(n + 1)/n: its numerator reads n.
        assert_eq!(stage(4), (BindingTime::Call, false));
        // An atom has its terms' binding time.
        assert_eq!(stage(5), (BindingTime::Call, false));
        assert_eq!(stage(6), (BindingTime::Parameter, true));
    }

    #[test]
    fn a_coefficient_with_no_value_is_not_affine() {
        let sys = system(
            "contract: {params: {k: {domain: int}}, for_some: {h: {domain: rat}, w: {domain: rat}},
              accepts: {a: [[$add, h, [$ratio, w, [$sub, k, k]]], [$add, h, [$mul, [$pow, [$sub, k, k], -1], w]], [$add, h, [$ratio, w, [$sub, k, 1]]],
                            [$add, h, [$ratio, [$sub, k, k], 1]]]}}
instances: {}",
        );
        let affine: Vec<bool> = forms(&sys, |_| true).iter().map(Option::is_some).collect();
        // A rest with no value as a rational function doesn't count.
        assert_eq!(affine, [false, false, true, true]);
    }

    proptest::proptest! {
        /// The rank does not depend on the order of the equations: the first
        /// basis of any order is as large.
        #[test]
        fn the_rank_does_not_depend_on_the_order_of_the_equations(
            text in proptest::prop_oneof![crate::testing::blocks(), crate::testing::case()],
            seed in proptest::prelude::any::<u64>(),
        ) {
            let Ok(case) = read_case(&text) else { return Ok(()) };
            let Ok(resolved) = resolve_case(&case) else { return Ok(()) };
            let sys = resolved.system;
            let unknowns: Vec<Unknown> = (0..sys.vars.len()).map(|i| Unknown::Var(VarId(i))).collect();
            let fs: Vec<Affine> = forms(&sys, |_| true).into_iter().flatten().collect();
            let mut order: Vec<&Affine> = fs.iter().collect();
            let mut state = seed | 1;
            for k in (1..order.len()).rev() {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                order.swap(k, (state % (k as u64 + 1)) as usize);
            }
            let mut c = Coefficients::new(&sys);
            let in_order: Vec<&Affine> = fs.iter().collect();
            let r = basis(&mut c, &in_order, &unknowns).len();
            proptest::prop_assert_eq!(basis(&mut c, &order, &unknowns).len(), r);
            proptest::prop_assert_eq!(rank(&c.rows(&in_order, &unknowns).unwrap()), r);
        }
    }
}
