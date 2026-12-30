//! The `latent` extension: internal variables the rounds leave unbound
//! (`spec/levels.md`, `latent`).
//!
//! An internal variable is an unknown, as a public one is, and the rounds bind
//! it where they can ([`crate::determine`]). Where they, the blocks and the
//! splits leave some unbound, a node over them may be **sealed**
//! ([`seal`]): a sym or a term that reads, among the unknowns not bound, only
//! internal variables, and that an equation defining nothing has alone on one
//! side, with no unknown not bound on its other side. The node is bound by
//! that equation, as a [`Seal`] in its case's system, and the rounds go on:
//! what reads it reads the other side's value ([`crate::eval::Evaluator`]),
//! and the unknowns of its definition are read by nothing through it
//! ([`System::unknowns_read`]).
//!
//! When nothing more is sealed, every observable must read an internal
//! variable left unbound only through a sealed node, apart from the
//! variable's own membership: the variables that [`escaping`] gives make the
//! determination `undetermined`. Then each sealed node has an **existence
//! condition** ([`existence`]): the membership its value must be in for its
//! variables to have values. It is decided for a sealed product
//! ([`product_existence`]) and for a sealed affine node
//! ([`affine_existence`]), whose lower bounds may leave gaps, the gaps of a
//! numerical semigroup ([`gaps`]). Any other sealed node is beyond profile.
//! The condition is an implied rule when the value the node is sealed with
//! reads only parameters, and a call requirement otherwise
//! ([`existence_time`]).

use std::collections::BTreeSet;

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{
    One,
    Signed,
    ToPrimitive,
    Zero,
};

use crate::{
    eval::Evaluator,
    expr::Rel,
    membership::{
        Domain,
        Excluded,
        Membership,
        Residue,
        Witness,
    },
    path::Path,
    rational::Rat,
    system::{
        BindingTime,
        Equation,
        Guard,
        GuardSide,
        NameRef,
        Operand,
        Seal,
        SealSource,
        System,
        TermId,
        TermKind,
        Unknown,
        VarId,
    },
};

/// The most gaps a sealed affine node's existence condition lists: a node
/// whose values miss more is not decided (`spec/levels.md`, `latent`).
pub const GAP_LIMIT: usize = 64;

/// The node to seal, when one is (`spec/levels.md`, `latent`, Sealing): of
/// the equations not yet used, in path order, the first that has alone on
/// one side a sym or a term that reads, among the unknowns not bound, only
/// internal variables, one at least, with no unknown not bound on its other
/// side. Gives the equation's index among `equations`, and the seal, in
/// round `round`. A variable's name alone is never sealed: the rounds bind
/// it.
///
/// ```
/// use caliper_contracts::{
///     latent::seal,
///     read::read_case,
///     resolve::resolve_case,
///     system::Unknown,
/// };
///
/// let case = read_case(
///     "contract: {for_some: {b: {domain: int}, gh: {domain: int_ge_1, witness: internal},
///                             gw: {domain: int_ge_1, witness: internal}},
///                 let: {tokens: [$mul, gh, gw]}, accepts: {t: [b, tokens]}}",
/// )
/// .unwrap();
/// let sys = resolve_case(&case).unwrap().system;
/// let equations = sys.equations();
/// let b_bound = |u: Unknown| u == Unknown::Var(caliper_contracts::system::VarId(0));
/// let (i, s) = seal(&sys, &equations, &[true, false], &b_bound, 1).unwrap();
/// assert_eq!(i, 1);
/// assert_eq!(s.at.to_string(), "let.tokens");
/// // With b unbound, b is no internal variable: t[0] seals nothing.
/// assert!(seal(&sys, &equations, &[false, true], &|_| false, 1).is_none());
/// ```
pub fn seal(
    sys: &System,
    equations: &[Equation],
    used: &[bool],
    is_bound: &dyn Fn(Unknown) -> bool,
    round: usize,
) -> Option<(usize, Seal)> {
    let free = |t: TermId| sys.unknowns_read(t).into_iter().all(is_bound);
    let over_internal = |t: TermId| {
        let unbound: Vec<Unknown> = sys
            .unknowns_read(t)
            .into_iter()
            .filter(|u| !is_bound(*u))
            .collect();
        sys.lone_var(t).is_none()
            && !unbound.is_empty()
            && unbound.iter().all(|u| match u {
                Unknown::Var(v) => sys.vars[v.0].witness == Witness::Internal,
                Unknown::Part(..) => false,
            })
    };
    for (i, eq) in equations.iter().enumerate() {
        if used[i] {
            continue;
        }
        let candidates: Vec<(TermId, SealSource)> = match *eq {
            Equation::Dim(d) => vec![(
                sys.accepts[d.shape.0].dims[d.index].term,
                SealSource::Dim(d),
            )],
            Equation::Rule(r) => {
                let rel = &sys.rules[r.0].relation;
                if rel.rel != Rel::Eq {
                    continue;
                }
                vec![
                    (rel.lhs, SealSource::Term(rel.rhs)),
                    (rel.rhs, SealSource::Term(rel.lhs)),
                ]
                .into_iter()
                .filter(|(_, other)| matches!(other, SealSource::Term(t) if free(*t)))
                .collect()
            }
            Equation::Defining(d) => {
                let division = &sys.divisions[d.0];
                let parts = [
                    Unknown::Part(d, crate::system::Part::Quotient),
                    Unknown::Part(d, crate::system::Part::Remainder),
                ];
                if parts.into_iter().all(is_bound) && division.divisor.is_none_or(free) {
                    vec![(division.dividend, SealSource::Defining(d))]
                } else {
                    vec![]
                }
            }
        };
        if let Some((side, source)) = candidates.into_iter().find(|(t, _)| over_internal(*t)) {
            let (node, at, term) = match sys.term(side).kind {
                TermKind::Ref(NameRef::Sym(s)) => {
                    (Operand::Sym(s), sys.syms[s.0].at.clone(), sys.syms[s.0].def)
                }
                _ => (Operand::Term(side), sys.term(side).at.clone(), side),
            };
            return Some((
                i,
                Seal {
                    node,
                    at,
                    term,
                    equation: *eq,
                    source,
                    round,
                    existence: None,
                },
            ));
        }
    }
    None
}

/// The internal variables left unbound that an observable reads other than
/// through a sealed node (`spec/levels.md`, `latent`, Non-escape), sorted by
/// name. The observables are the equations not used, given as `left`, the
/// comparison rules, the declared requirements with their guards, the case's
/// `guards`, the yielded dims, and the syms' declared memberships. A
/// variable's own membership reads it, and is no observable.
///
/// ```
/// use caliper_contracts::{
///     latent::escaping,
///     read::read_case,
///     resolve::resolve_case,
///     system::{
///         Unknown,
///         VarId,
///     },
/// };
///
/// let case = read_case(
///     "contract: {for_some: {gh: {domain: int_ge_1, witness: internal}, gw: {domain: int_ge_1, witness: internal}},
///                 let: {tokens: [$mul, gh, gw]}, accepts: {t: [tokens]}, yields: {z: [gh]}}",
/// )
/// .unwrap();
/// let sys = resolve_case(&case).unwrap().system;
/// let latent = |v: VarId| sys.vars[v.0].name.starts_with('g');
/// let names: Vec<&str> = escaping(&sys, &[], &[], &latent)
///     .iter()
///     .map(|v| sys.vars[v.0].name.as_str())
///     .collect();
/// assert_eq!(names, ["gh"]);
/// ```
pub fn escaping(
    sys: &System,
    left: &[Equation],
    guards: &[&Guard],
    latent: &dyn Fn(VarId) -> bool,
) -> Vec<VarId> {
    let mut read: Vec<Unknown> = Vec::new();
    for eq in left {
        read.extend(sys.equation_unknowns(*eq));
    }
    let mut terms: Vec<TermId> = Vec::new();
    for r in &sys.rules {
        if r.relation.rel != Rel::Eq {
            terms.extend([r.relation.lhs, r.relation.rhs]);
        }
    }
    for d in &sys.requires {
        terms.push(d.term);
        for w in &d.when {
            terms.extend([w.lhs, w.rhs]);
        }
    }
    for g in guards {
        for side in [&g.lhs, &g.rhs] {
            if let GuardSide::Term(t) = side {
                terms.push(*t);
            }
        }
    }
    for shape in &sys.yields {
        terms.extend(shape.dims.iter().map(|d| d.term));
    }
    for s in &sys.syms {
        if s.membership.is_some() {
            terms.push(s.def);
        }
    }
    for t in terms {
        read.extend(sys.unknowns_read(t));
    }
    let mut out: Vec<VarId> = read
        .into_iter()
        .filter_map(|u| match u {
            Unknown::Var(v) if latent(v) => Some(v),
            _ => None,
        })
        .collect();
    out.sort_by(|a, b| sys.vars[a.0].name.cmp(&sys.vars[b.0].name));
    out.dedup();
    out
}

/// The binding time of a sealed node's existence condition: parameter time
/// (an implied rule) when the value it is sealed with reads only parameters,
/// and call time (a call requirement) otherwise.
pub fn existence_time(
    sys: &System,
    seal: &Seal,
) -> BindingTime {
    match seal.source {
        SealSource::Term(t) if sys.term(t).bt.is_parameter_time() => BindingTime::Parameter,
        _ => BindingTime::Call,
    }
}

/// What a sealed node's definition is, through syms.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Form {
    /// A product of variables, each occurring once.
    Product(Vec<VarId>),
    /// `a₁·h₁ + … + aₙ·hₙ + b`: variables, each occurring once, with
    /// constant coefficients, and a constant.
    Affine(Vec<(VarId, Rat)>, Rat),
    /// Anything else.
    Other,
}

/// The term a term stands for, through syms; `None` when the way reaches a
/// sealed node other than `root`, which is a value, not a definition over
/// variables.
fn through(
    sys: &System,
    t: TermId,
    root: TermId,
) -> Option<TermId> {
    let mut t = t;
    loop {
        if t != root && sys.seal(t).is_some() {
            return None;
        }
        match sys.term(t).kind {
            TermKind::Ref(NameRef::Sym(s)) => t = sys.syms[s.0].def,
            _ => return Some(t),
        }
    }
}

/// The factors of a product of variables, nested products flattened.
fn product(
    sys: &System,
    t: TermId,
    root: TermId,
    out: &mut Vec<VarId>,
) -> Option<()> {
    let t = through(sys, t, root)?;
    match &sys.term(t).kind {
        TermKind::Ref(NameRef::Var(v)) => {
            out.push(*v);
            Some(())
        }
        TermKind::Op(crate::expr::Op::Mul, args) => {
            for a in args {
                product(sys, *a, root, out)?;
            }
            Some(())
        }
        _ => None,
    }
}

/// Adds `scale` times `t` to an affine form: each variable with its
/// coefficient, and the constant `rest`.
fn affine(
    sys: &System,
    t: TermId,
    root: TermId,
    scale: &Rat,
    terms: &mut Vec<(VarId, Rat)>,
    rest: &mut Rat,
) -> Option<()> {
    use crate::expr::Op;
    let t = through(sys, t, root)?;
    let constant = |t: TermId| -> Option<Rat> {
        if sys.term(t).bt != BindingTime::Constant {
            return None;
        }
        Evaluator::constant(sys).term(t).value
    };
    if t != root && sys.term(t).bt == BindingTime::Constant {
        *rest = rest.clone() + scale.clone() * constant(t)?;
        return Some(());
    }
    match &sys.term(t).kind {
        TermKind::Ref(NameRef::Var(v)) => {
            terms.push((*v, scale.clone()));
            Some(())
        }
        TermKind::Op(Op::Add, args) => {
            for a in args {
                affine(sys, *a, root, scale, terms, rest)?;
            }
            Some(())
        }
        TermKind::Op(Op::Sub, args) => {
            affine(sys, args[0], root, scale, terms, rest)?;
            affine(sys, args[1], root, &-scale.clone(), terms, rest)
        }
        TermKind::Op(Op::Neg, args) => affine(sys, args[0], root, &-scale.clone(), terms, rest),
        TermKind::Op(Op::Mul, args) => {
            let mut scale = scale.clone();
            let mut inner = None;
            for a in args {
                match constant(*a) {
                    Some(c) => scale = scale * c,
                    None if inner.is_none() => inner = Some(*a),
                    None => return None,
                }
            }
            affine(sys, inner?, root, &scale, terms, rest)
        }
        TermKind::Op(Op::Ratio, args) => {
            let c = constant(args[1])?;
            affine(sys, args[0], root, &scale.checked_div(&c)?, terms, rest)
        }
        _ => None,
    }
}

/// The form of a sealed node's definition.
fn form_of(
    sys: &System,
    seal: &Seal,
) -> Form {
    let mut vars = Vec::new();
    if matches!(
        sys.term(seal.term).kind,
        TermKind::Op(crate::expr::Op::Mul, _)
    ) && product(sys, seal.term, seal.term, &mut vars).is_some()
    {
        return Form::Product(vars);
    }
    let mut terms = Vec::new();
    let mut rest = Rat::zero();
    match affine(
        sys,
        seal.term,
        seal.term,
        &Rat::one(),
        &mut terms,
        &mut rest,
    ) {
        Some(()) => Form::Affine(terms, rest),
        None => Form::Other,
    }
}

/// Whether each variable occurs once.
fn once<T>(vars: impl Iterator<Item = (VarId, T)>) -> bool {
    let mut seen = BTreeSet::new();
    vars.into_iter().all(|(v, _)| seen.insert(v))
}

/// The existence condition of a sealed product (`spec/levels.md`, `latent`):
/// its values are the products of its variables' values. `{domain: int, ge:
/// 1}` when each variable's membership is that; `{domain: rat, gt: 0}` when
/// each is one of the two, and one at least the second. `None` for any other
/// membership: one that sets more, such as an upper limit or a residue,
/// isn't one of these.
///
/// ```
/// use caliper_contracts::{
///     latent::product_existence,
///     membership::Membership,
/// };
///
/// let int = Membership::int_ge_1();
/// let rat = Membership::rat_gt_0();
/// assert_eq!(product_existence(&[&int, &int]), Some(int.clone()));
/// assert_eq!(product_existence(&[&int, &rat]), Some(rat.clone()));
/// let capped = Membership::int_ge_1().with_upper(64.into(), false);
/// assert_eq!(product_existence(&[&int, &capped]), None);
/// ```
pub fn product_existence(memberships: &[&Membership]) -> Option<Membership> {
    let int = Membership::int_ge_1();
    let rat = Membership::rat_gt_0();
    if memberships.iter().all(|m| **m == int) {
        Some(int)
    } else if memberships.iter().all(|m| **m == int || **m == rat) {
        Some(rat)
    } else {
        None
    }
}

/// The least integer a lower bound admits.
fn least(bound: &crate::membership::Bound) -> BigInt {
    let floor = bound
        .value
        .div_floor(&Rat::one())
        .and_then(|f| f.to_integer())
        .expect("a floor is an integer");
    if bound.strict || !bound.value.is_integer() {
        floor + BigInt::one()
    } else {
        floor
    }
}

/// The existence condition of a sealed affine node `a₁·h₁ + … + aₙ·hₙ + b`
/// (`spec/levels.md`, `latent`), from each variable's coefficient and
/// membership, and `b`. Each membership must be `{domain: int}` with at most a
/// lower and an upper bound. It is decided in two cases:
///
/// - **the bounds can't bind:** some variables have neither bound, and the
///   greatest common divisor `g` of their coefficients divides every
///   coefficient: `{domain: int}`, with `mod: g, rem: b mod g` when `g > 1`;
/// - **lower bounds bind:** every coefficient is positive, and every variable
///   has a lower bound and no upper bound. With `m₀` the least value, and `g`
///   the greatest common divisor of the coefficients: `{domain: int, ge: m₀}`,
///   with `mod: g, rem: m₀ mod g` when `g > 1`, and with `ne` holding `m₀ +
///   g·k` for each gap `k` of the coefficients over `g` ([`gaps`]).
///
/// `None` otherwise, and when there are more than [`GAP_LIMIT`] gaps.
///
/// ```
/// use caliper_contracts::{
///     latent::affine_existence,
///     membership::{
///         Domain,
///         Membership,
///     },
/// };
/// use num_bigint::BigInt;
///
/// let ge_1 = Membership::of(Domain::Int).with_lower(1.into(), false);
/// let n = |k: i64| BigInt::from(k);
/// let m = affine_existence(&[(n(3), &ge_1), (n(5), &ge_1)], &n(0)).unwrap();
/// assert_eq!(m.to_string(), "{domain: int, ge: 8, ne: [9, 10, 12, 15]}");
/// let free = Membership::of(Domain::Int);
/// let m = affine_existence(&[(n(2), &free), (n(6), &ge_1)], &n(1)).unwrap();
/// assert_eq!(m.to_string(), "{domain: int, mod: 2, rem: 1}");
/// // An upper bound that binds isn't decided.
/// let le_4 = Membership::of(Domain::Int).with_upper(4.into(), false);
/// assert_eq!(
///     affine_existence(&[(n(1), &le_4), (n(1), &ge_1)], &n(0)),
///     None
/// );
/// ```
pub fn affine_existence(
    terms: &[(BigInt, &Membership)],
    b: &BigInt,
) -> Option<Membership> {
    let plain =
        |m: &Membership| m.domain() == Domain::Int && m.ne().is_none() && m.residue().is_none();
    if terms.is_empty() || !terms.iter().all(|(a, m)| !a.is_zero() && plain(m)) {
        return None;
    }
    let gcd = |coefficients: &mut dyn Iterator<Item = &BigInt>| {
        coefficients.fold(BigInt::zero(), |g, a| g.gcd(a))
    };
    let with_residue = |m: Membership, g: &BigInt, at: &BigInt| {
        if g > &BigInt::one() {
            m.with_residue(
                Residue::new(g.clone(), at.mod_floor(g)).expect("a residue modulo g > 1"),
            )
        } else {
            m
        }
    };
    let unbounded: Vec<&BigInt> = terms
        .iter()
        .filter(|(_, m)| m.lower().is_none() && m.upper().is_none())
        .map(|(a, _)| a)
        .collect();
    if !unbounded.is_empty() {
        let g = gcd(&mut unbounded.into_iter());
        if terms.iter().all(|(a, _)| a.is_multiple_of(&g)) {
            return Some(with_residue(Membership::of(Domain::Int), &g, b));
        }
    }
    if terms
        .iter()
        .all(|(a, m)| a.is_positive() && m.lower().is_some() && m.upper().is_none())
    {
        let m0 = terms.iter().fold(b.clone(), |acc, (a, m)| {
            acc + a * least(m.lower().expect("a lower bound"))
        });
        let g = gcd(&mut terms.iter().map(|(a, _)| a));
        let generators: Vec<BigInt> = terms.iter().map(|(a, _)| a / &g).collect();
        let missed = gaps(&generators)?;
        let mut m = Membership::of(Domain::Int).with_lower(Rat::from_bigint(m0.clone()), false);
        if let Some(ne) = Excluded::new(
            missed
                .iter()
                .map(|k| Rat::from_bigint(&m0 + &g * k))
                .collect(),
        ) {
            m = m.with_excluded(ne);
        }
        return Some(with_residue(m, &g, &m0));
    }
    None
}

/// The gaps of the numerical semigroup that positive integers generate, whose
/// greatest common divisor is 1: the numbers ≥ 1 that are no sum of them, each
/// taken any number of times, in increasing order. `None` when there are more
/// than [`GAP_LIMIT`].
///
/// Every number below the least generator `a` is a gap, so `a` is at most
/// `GAP_LIMIT + 1`. The gaps are read from the Apéry set: for each residue `r`
/// modulo `a`, the least sum `w(r)` congruent to `r`; the gaps in `r`'s class
/// are those below `w(r)`.
///
/// ```
/// use caliper_contracts::latent::gaps;
/// use num_bigint::BigInt;
///
/// let n =
///     |ks: &[i64]| ks.iter().map(|k| BigInt::from(*k)).collect::<Vec<_>>();
/// assert_eq!(gaps(&n(&[3, 5])), Some(n(&[1, 2, 4, 7])));
/// assert_eq!(gaps(&n(&[1, 7])), Some(vec![]));
/// // 13 and 17 miss 96 numbers.
/// assert_eq!(gaps(&n(&[13, 17])), None);
/// ```
pub fn gaps(generators: &[BigInt]) -> Option<Vec<BigInt>> {
    let a = generators.iter().min()?;
    let a = a.to_usize().filter(|a| *a <= GAP_LIMIT + 1)?;
    let mut w: Vec<Option<BigInt>> = vec![None; a];
    w[0] = Some(BigInt::zero());
    let mut done = vec![false; a];
    loop {
        let next = (0..a)
            .filter(|r| !done[*r])
            .filter_map(|r| w[r].clone().map(|x| (x, r)))
            .min();
        let Some((x, r)) = next else {
            break;
        };
        done[r] = true;
        for g in generators {
            let to = ((BigInt::from(r) + g) % BigInt::from(a))
                .to_usize()
                .expect("a residue");
            let y = &x + g;
            if w[to].as_ref().is_none_or(|z| y < *z) {
                w[to] = Some(y);
            }
        }
    }
    let w: Vec<BigInt> = w
        .into_iter()
        .map(|x| x.expect("generators with no common factor reach every residue"))
        .collect();
    let count = w.iter().enumerate().fold(BigInt::zero(), |n, (r, x)| {
        n + (x - BigInt::from(r)) / BigInt::from(a)
    });
    if count > BigInt::from(GAP_LIMIT) {
        return None;
    }
    let mut out = Vec::new();
    for (r, x) in w.iter().enumerate().skip(1) {
        let mut k = BigInt::from(r);
        while &k < x {
            out.push(k.clone());
            k += BigInt::from(a);
        }
    }
    out.sort();
    Some(out)
}

/// The existence conditions of a case's sealed nodes, in the order sealed,
/// when each is decided (`spec/levels.md`, `latent`, Existence); otherwise
/// the path of the first sealed node, in path order, that isn't. `latent`
/// says which variables the rounds leave unbound.
///
/// A sealed product's variables, and a sealed affine node's, must each be left
/// unbound, and occur once. A variable of a sealed product may be read by
/// other sealed nodes when each is a sealed product, the variable's
/// membership is `{domain: int, ge: 1}`, and each of them has a private
/// variable, one that no other sealed node reads. A sealed affine node's
/// variables are read by no other sealed node, and its coefficients and its
/// constant are integers.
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
/// };
///
/// let beyond = |text: &str| {
///     let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
///     match determine(&sys, &implemented_profile()) {
///         Determination::BeyondProfile { at, .. } => {
///             at.map(|a| a.to_string())
///         }
///         _ => None,
///     }
/// };
/// // c must be a multiple of a: no requirement at one path says so.
/// let tied = "contract: {for_some: {gh: {domain: int_ge_1, witness: internal},
///     gw: {domain: int_ge_1, witness: internal}, gd: {domain: int_ge_1, witness: internal}},
///     let: {a: [$mul, gh, gw], c: [$mul, gh, gw, gd]}, accepts: {t: [a, c]}}";
/// assert_eq!(beyond(tied).as_deref(), Some("let.a"));
/// ```
pub fn existence(
    sys: &System,
    latent: &dyn Fn(VarId) -> bool,
) -> Result<Vec<Membership>, Path> {
    let forms: Vec<Form> = sys.seals.iter().map(|s| form_of(sys, s)).collect();
    let over: Vec<BTreeSet<VarId>> = sys
        .seals
        .iter()
        .map(|s| {
            sys.unknowns_beneath(s.term)
                .into_iter()
                .filter_map(|u| match u {
                    Unknown::Var(v) => Some(v),
                    Unknown::Part(..) => None,
                })
                .collect()
        })
        .collect();
    let readers =
        |v: VarId| -> Vec<usize> { (0..over.len()).filter(|i| over[*i].contains(&v)).collect() };
    let private = |i: usize| over[i].iter().any(|v| readers(*v) == [i]);
    let membership = |v: &VarId| &sys.vars[v.0].membership;
    let decided: Vec<Option<Membership>> = (0..sys.seals.len())
        .map(|i| match &forms[i] {
            Form::Product(vars) => {
                if !vars.iter().all(|v| latent(*v)) || !once(vars.iter().map(|v| (*v, ()))) {
                    return None;
                }
                let shared_ok = vars.iter().all(|v| {
                    let rs = readers(*v);
                    rs.len() == 1
                        || (*membership(v) == Membership::int_ge_1()
                            && rs
                                .iter()
                                .all(|r| matches!(forms[*r], Form::Product(_)) && private(*r)))
                });
                if !shared_ok {
                    return None;
                }
                let ms: Vec<&Membership> = vars.iter().map(membership).collect();
                product_existence(&ms)
            }
            Form::Affine(terms, b) => {
                if !terms.iter().all(|(v, _)| latent(*v) && readers(*v) == [i])
                    || !once(terms.iter().map(|(v, a)| (*v, a)))
                {
                    return None;
                }
                let integers: Option<Vec<(BigInt, &Membership)>> = terms
                    .iter()
                    .map(|(v, a)| Some((a.to_integer()?, membership(v))))
                    .collect();
                affine_existence(&integers?, &b.to_integer()?)
            }
            Form::Other => None,
        })
        .collect();
    let undecided = sys
        .seals
        .iter()
        .zip(&decided)
        .filter(|(_, d)| d.is_none())
        .map(|(s, _)| s.at.clone())
        .min();
    match undecided {
        Some(at) => Err(at),
        None => Ok(decided.into_iter().flatten().collect()),
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn n(k: i64) -> BigInt {
        BigInt::from(k)
    }

    /// Every number up to `limit` that no sum of the generators reaches.
    fn missed_up_to(
        generators: &[i64],
        limit: i64,
    ) -> Vec<BigInt> {
        let mut reached = vec![false; (limit + 1) as usize];
        reached[0] = true;
        for x in 1..=limit {
            reached[x as usize] = generators
                .iter()
                .any(|g| *g <= x && reached[(x - g) as usize]);
        }
        (1..=limit)
            .filter(|x| !reached[*x as usize])
            .map(n)
            .collect()
    }

    #[test]
    fn the_gaps_of_the_spec_s_examples() {
        assert_eq!(gaps(&[n(2), n(3)]), Some(vec![n(1)]));
        assert_eq!(gaps(&[n(1), n(1)]), Some(vec![]));
        assert_eq!(gaps(&[n(13), n(17)]), None);
        // 65 generators past the limit: 1 to 64 are gaps, and no more.
        assert_eq!(gaps(&[n(65), n(66)]).map(|g| g.len()), None);
        assert_eq!(
            gaps(&(65..130).map(n).collect::<Vec<_>>()),
            Some((1..65).map(n).collect())
        );
        // A huge generator beside a small one.
        let big: BigInt = BigInt::from(1u64 << 60) + BigInt::one();
        assert_eq!(gaps(&[n(2), big.clone()]).map(|g| g.len()), None);
        assert_eq!(gaps(&[n(1), big]), Some(vec![]));
    }

    #[test]
    fn product_existence_reads_the_memberships_literally() {
        let gt_0 = Membership::of(Domain::Int).with_lower(Rat::zero(), true);
        assert_eq!(product_existence(&[&Membership::int_ge_1(), &gt_0]), None);
        assert_eq!(
            product_existence(&[&Membership::rat_gt_0(), &Membership::rat_gt_0()]),
            Some(Membership::rat_gt_0())
        );
    }

    #[test]
    fn affine_existence_by_case() {
        let free = Membership::of(Domain::Int);
        let ge = |k: i64| Membership::of(Domain::Int).with_lower(k.into(), false);
        let gt = |k: &str| Membership::of(Domain::Int).with_lower(k.parse().unwrap(), true);
        let le = |k: i64| Membership::of(Domain::Int).with_upper(k.into(), false);
        let show = |m: Option<Membership>| m.map(|m| m.to_string());
        // A free variable whose coefficient divides every other.
        assert_eq!(
            show(affine_existence(&[(n(2), &free), (n(6), &le(3))], &n(1))),
            Some("{domain: int, mod: 2, rem: 1}".into())
        );
        assert_eq!(
            show(affine_existence(&[(n(1), &free), (n(-1), &free)], &n(5))),
            Some("{domain: int}".into())
        );
        // Not dividing: the bounds may bind.
        assert_eq!(
            affine_existence(&[(n(2), &free), (n(3), &ge(1))], &n(0)),
            None
        );
        // Lower bounds, with a shared factor and one gap.
        assert_eq!(
            show(affine_existence(&[(n(4), &ge(1)), (n(6), &gt("0"))], &n(1))),
            Some("{domain: int, ge: 11, ne: 13, mod: 2, rem: 1}".into())
        );
        // A rational lower bound: the least integer above it.
        assert_eq!(
            show(affine_existence(
                &[(n(1), &gt("3/2")), (n(1), &ge(0))],
                &n(0)
            )),
            Some("{domain: int, ge: 2}".into())
        );
        // Coefficients of both signs, or an upper bound, aren't decided.
        assert_eq!(
            affine_existence(&[(n(1), &ge(1)), (n(-1), &ge(1))], &n(0)),
            None
        );
        let both = Membership::of(Domain::Int)
            .with_lower(Rat::one(), false)
            .with_upper(4.into(), false);
        assert_eq!(
            affine_existence(&[(n(1), &both), (n(1), &ge(1))], &n(0)),
            None
        );
        // A membership that sets more isn't one of these.
        let even = Membership::of(Domain::Int).with_residue(Residue::new(n(2), n(0)).unwrap());
        assert_eq!(
            affine_existence(&[(n(1), &even), (n(1), &free)], &n(0)),
            None
        );
        assert_eq!(
            affine_existence(&[(n(1), &Membership::rat_gt_0()), (n(1), &free)], &n(0)),
            None
        );
    }

    /// A variable's membership: `{domain: int}`, with a lower bound or an
    /// upper bound or both, each `ge`/`gt` or `le`/`lt`, near 0.
    fn bounded() -> impl Strategy<Value = Membership> {
        let side = prop::option::of((-2i64..3, any::<bool>()));
        (side.clone(), side).prop_map(|(lower, upper)| {
            let mut m = Membership::of(Domain::Int);
            if let Some((k, strict)) = lower {
                m = m.with_lower(k.into(), strict);
            }
            if let Some((k, strict)) = upper {
                m = m.with_upper((k + 3).into(), strict);
            }
            m
        })
    }

    /// The values in `window` that `Σ aᵢ·hᵢ + b` reaches, by brute force: the
    /// variables but the last over `[-48, 48]`, wide enough for coefficients
    /// of at most 3, bounds near 0 and a window near 0, and the last solved
    /// exactly.
    fn reached(
        parts: &[(i64, Membership)],
        b: i64,
        window: std::ops::RangeInclusive<i64>,
    ) -> BTreeSet<i64> {
        const X: i64 = 48;
        const S: i64 = 3 * X * 2;
        let (last, rest) = parts.split_last().unwrap();
        let mut sums = vec![false; (2 * S + 1) as usize];
        sums[S as usize] = true;
        for (a, m) in rest {
            let mut next = vec![false; sums.len()];
            for (i, _) in sums.iter().enumerate().filter(|(_, on)| **on) {
                for x in (-X..=X).filter(|x| m.contains(&Rat::from(*x))) {
                    next[(i as i64 + a * x) as usize] = true;
                }
            }
            sums = next;
        }
        window
            .filter(|v| {
                sums.iter().enumerate().any(|(i, on)| {
                    let need = v - b - (i as i64 - S);
                    *on && need % last.0 == 0 && last.1.contains(&Rat::from(need / last.0))
                })
            })
            .collect()
    }

    fn coefficient() -> impl Strategy<Value = i64> {
        prop_oneof![-3i64..0, 1i64..4]
    }

    /// A contract with one sealed affine node, `Σ aᵢ·hᵢ + b`, read by `t`.
    fn sealed_affine(
        parts: &[(i64, Membership)],
        b: i64,
    ) -> String {
        let vars: Vec<String> = parts
            .iter()
            .enumerate()
            .map(|(i, (_, m))| {
                let m = m.to_string();
                format!("h{i}: {}, witness: internal}}", &m[..m.len() - 1])
            })
            .collect();
        let terms: Vec<String> = parts
            .iter()
            .enumerate()
            .map(|(i, (a, _))| format!("[$mul, {a}, h{i}]"))
            .collect();
        format!(
            "contract: {{for_some: {{{}}}, let: {{s: [$add, {}, {b}]}}, accepts: {{t: [s]}}}}",
            vars.join(", "),
            terms.join(", ")
        )
    }

    proptest! {
        /// The solve of a contract with a sealed affine node accepts a given
        /// value exactly when its variables reach it; and is beyond profile
        /// exactly when [`affine_existence`] doesn't decide it.
        #[test]
        fn a_sealed_affine_node_accepts_exactly_the_values_its_variables_reach(
            parts in prop::collection::vec(
                (coefficient(), prop_oneof![bounded(), Just(Membership::of(Domain::Int))]),
                2..4,
            ),
            b in -2i64..3,
        ) {
            use crate::{
                determine::{Determination, implemented_profile},
                process::{InstanceOutcome, InvocationOutcome, ProcessInvocation, ProcessTemplate, TargetConfig},
                read::read_case,
                resolve::resolve_case,
            };
            let nonempty = |m: &Membership| (-10i64..=10).any(|x| m.contains(&Rat::from(x)));
            prop_assume!(parts.iter().all(|(_, m)| nonempty(m)));
            let text = sealed_affine(&parts, b);
            let case = read_case(&text).unwrap();
            let system = resolve_case(&case).unwrap().system;
            let t = ProcessTemplate::compile(case.contract, system, &implemented_profile(), TargetConfig::default());
            let terms: Vec<(BigInt, &Membership)> = parts.iter().map(|(a, m)| (n(*a), m)).collect();
            let decided = affine_existence(&terms, &n(b)).is_some();
            match t.determination() {
                Determination::Solvable(_) => prop_assert!(decided, "{}", text),
                Determination::BeyondProfile { .. } => {
                    prop_assert!(!decided, "{}", text);
                    return Ok(());
                }
                d => return Err(TestCaseError::fail(format!("{text}: {d:?}"))),
            }
            let InstanceOutcome::Instantiated(i) = t.instantiate(vec![]) else {
                panic!("instantiated")
            };
            let reached = reached(&parts, b, 1..=12);
            for v in 1i64..=12 {
                let given = ProcessInvocation { shapes: vec![vec![Rat::from(v)]] };
                let accepted = matches!(i.invoke(&given), Some(InvocationOutcome::Accepted(_)));
                prop_assert_eq!(accepted, reached.contains(&v), "{} at {}", text, v);
            }
        }

        #[test]
        fn gaps_match_a_brute_force_enumeration(
            generators in prop::collection::vec(1i64..14, 1..4)
                .prop_filter("no common factor", |gs| gs.iter().fold(0, |g, a| num_integer::gcd(g, *a)) == 1),
        ) {
            let a = *generators.iter().min().unwrap();
            let b = *generators.iter().max().unwrap();
            // Every gap is below the Frobenius bound (a − 1)(b − 1).
            let missed = missed_up_to(&generators, (a - 1) * (b - 1) + 1);
            let given: Vec<BigInt> = generators.iter().map(|g| n(*g)).collect();
            match gaps(&given) {
                Some(found) => prop_assert_eq!(found, missed),
                None => prop_assert!(missed.len() > GAP_LIMIT),
            }
        }

        #[test]
        fn a_decided_affine_node_requires_exactly_the_values_it_reaches(
            parts in prop::collection::vec(
                (coefficient(), prop_oneof![bounded(), Just(Membership::of(Domain::Int))]),
                2..4,
            ),
            b in -2i64..3,
        ) {
            // A membership with no value leaves the node none.
            let nonempty = |m: &Membership| (-10i64..=10).any(|x| m.contains(&Rat::from(x)));
            prop_assume!(parts.iter().all(|(_, m)| nonempty(m)));
            let terms: Vec<(BigInt, &Membership)> = parts.iter().map(|(a, m)| (n(*a), m)).collect();
            let Some(required) = affine_existence(&terms, &n(b)) else {
                return Ok(());
            };
            let reached = reached(&parts, b, -8..=8);
            for v in -8i64..=8 {
                prop_assert_eq!(
                    required.contains(&Rat::from(v)),
                    reached.contains(&v),
                    "{} at {}", required, v
                );
            }
        }
    }
}
