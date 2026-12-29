//! Stage 3, determine: the reference determination, at L0 to L3.
//!
//! Determine decides, from structure alone, whether the contract is within the
//! profile, and which equation defines each variable (`spec/stages.md`,
//! determine; `spec/levels.md`, L0 to L3). At L0 a variable is bound only by a
//! direct read, in round 0, or by an equality rule with the variable alone on
//! one side and only bound values on the other, in the rounds after. L1 adds
//! rounds of inversion ([`crate::invert`]): when L0's rounds stall, one round
//! binds each variable still unbound that an equation defines, and L0's rounds
//! run again. L2 adds rounds of blocks ([`crate::affine`]): when a round of
//! inversion binds nothing, the affine equations left are taken together, and
//! each block of their well-determined part that reads only its own unknowns
//! binds them ([`crate::dm`]). L3 opens each division whose dividend reads a
//! variable, and whose divisor reads none, into a quotient and a remainder
//! ([`Unknown::Part`]): every term of the division reads them, not its
//! dividend. A division whose dividend is bound is bound with it, at every
//! level. When the rounds over the variables stall, the quotients and
//! remainders left join them as unknowns, with the divisions' defining
//! equations, and the rounds go on. Every equation that defines no unknown is
//! a check.
//!
//! A level cuts only the determination (`spec/levels.md`, What a level cuts):
//! every operator and relation, whatever its level, may appear wherever forward
//! evaluation reaches it from values already bound, and an equation that reads
//! one over bound values alone is a check. So `x: [h, w, [$max, h, w]]` is
//! solved at L0, with `x₂` a check.
//!
//! An internal variable ([`Witness::Internal`]) is an unknown as a public one
//! is, and the rounds bind it where they can; only its value is never given
//! back. This implementation has no `latent` extension, so a contract whose
//! rounds leave an internal variable unbound is beyond profile, needing the
//! level and `latent` (`spec/levels.md`, `latent`).
//!
//! When the rounds leave an unknown unbound, the determination is beyond
//! profile when an equation that defines no variable reads an unbound one
//! through a term above the level: it needs that term's level. Otherwise, it
//! is beyond profile when an internal variable is unbound. Otherwise, at
//! L0, which can't tell an undetermined contract from one that needs
//! inversion, it needs L1 (`spec/format.md`, The determination's outcome).
//! From L1 it is `undetermined` when the Dulmage–Mendelsohn decomposition of
//! what is left has an under-determined part, whose variables are `free`; and
//! beyond profile when it has none: at L1 needing L2, and from L2 needing
//! `monomial`, or more. At L3, an under-determined part that holds a quotient
//! or a remainder is a stride family, beyond profile, needing `propagate`.
//!
//! An inversion is admitted on the assumption that its equation is one-to-one
//! in the unknown, and a block on the assumption that it is nonsingular. Where
//! that depends on parameter values, the reference publishes it as a
//! determinacy [`Condition`], or a block condition
//! ([`Reference::block_conditions`]).

use std::{
    collections::BTreeMap,
    fmt,
    sync::Arc,
};

use crate::{
    affine::{
        Affine,
        Block,
        Coefficients,
        affine_form,
        basis,
    },
    dm,
    eval::{
        Def,
        Defs,
        Side,
    },
    expr::Rel,
    invert::try_define,
    membership::{
        Membership,
        Witness,
    },
    path::Path,
    profile::{
        Extension,
        Level,
        Profile,
    },
    system::{
        BindingTime,
        DimRef,
        DivId,
        Equation,
        NameRef,
        Operand,
        Part,
        Requirement,
        RuleId,
        System,
        TermId,
        TermKind,
        Unknown,
        VarId,
    },
};

/// The profile this implementation determines at: L3, with no extensions.
///
/// ```
/// use dimsolve::{
///     determine::implemented_profile,
///     profile::Level,
/// };
///
/// assert_eq!(implemented_profile().level(), Level::L3);
/// ```
pub fn implemented_profile() -> Profile {
    Profile::of_level(Level::L3)
}

/// The determination's outcome.
#[derive(Clone, Debug, PartialEq)]
pub enum Determination {
    /// The parameters and the accepted shapes determine every variable,
    /// public and internal.
    Solvable(Reference),
    /// Some public variables are never determined: `free`, sorted.
    Undetermined {
        /// The free variables' names, sorted.
        free: Vec<String>,
    },
    /// The contract needs more than the profile. Both fields are for
    /// information only.
    BeyondProfile {
        /// What it needs.
        needs: Profile,
        /// Where, when known.
        at: Option<Path>,
    },
}

impl Determination {
    /// The outcome's name, as a result writes it.
    pub fn outcome_name(&self) -> &'static str {
        match self {
            Determination::Solvable(_) => "solvable",
            Determination::Undetermined { .. } => "undetermined",
            Determination::BeyondProfile { .. } => "beyond_profile",
        }
    }
}

/// The reference determination of a solvable contract: which equation, or
/// block, defines each unknown, in which round, and the equations left over,
/// which are checks.
#[derive(Clone, Debug, PartialEq)]
pub struct Reference {
    /// Each unknown's definition.
    pub defs: Defs,
    /// The unknowns each round binds, in the order bound: a division's
    /// quotient and remainder bound with its dividend among them, in the round
    /// that binds the dividend.
    pub rounds: Vec<Vec<Unknown>>,
    /// The accepted dims that define no unknown: `equality` checks, in path
    /// order.
    pub dim_checks: Vec<DimRef>,
    /// The rules that define no unknown: checks, in path order.
    pub rule_checks: Vec<RuleId>,
    /// The defining equations that define nothing, of the divisions whose
    /// quotients and remainders equations or blocks bind: `equality` checks,
    /// in path order. One whose division is bound with its dividend holds by
    /// construction, and is not among them.
    pub defining_checks: Vec<DivId>,
    /// The blocks, in the order bound: by round, then by first equation.
    pub blocks: Vec<Arc<Block>>,
}

/// A determinacy condition: a requirement over parameters that an inversion
/// needs to be one-to-one in its unknown, checked at instantiate.
#[derive(Clone, Debug, PartialEq)]
pub struct Condition {
    /// The unknown whose defining equation needs it.
    pub unknown: Unknown,
    /// The requirement: `rat_ne_0` on an operand, with no guards at L1.
    pub requirement: Requirement,
}

impl Reference {
    /// The determinacy conditions of the defining equations, in the order of
    /// `at`: the requirements of the inversions, and, for a quotient that its
    /// defining equation gives, a parameter divisor's `rat_ne_0`.
    ///
    /// ```
    /// use dimsolve::{
    ///     determine::{
    ///         Determination,
    ///         determine,
    ///         implemented_profile,
    ///     },
    ///     read::read_case,
    ///     resolve::resolve_case,
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {params: {tile: {domain: int}}, for_some: {h: {domain: int}}, accepts: {a: [[$mul, h, tile]]}}\ninstances: {}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let Determination::Solvable(r) = determine(&sys, &implemented_profile()) else {
    ///     panic!()
    /// };
    /// let at: Vec<String> = r.conditions(&sys).iter().map(|c| c.requirement.at.to_string()).collect();
    /// assert_eq!(at, ["accepts.a[0].$mul[1]"]);
    /// ```
    pub fn conditions(
        &self,
        sys: &System,
    ) -> Vec<Condition> {
        let mut out: Vec<Condition> = Vec::new();
        for def in self
            .defs
            .vars
            .iter()
            .chain(self.defs.parts.iter().flatten())
        {
            match def {
                Def::Inverse(inv) => {
                    out.extend(
                        inv.conditions(sys)
                            .into_iter()
                            .map(|requirement| Condition {
                                unknown: inv.unknown,
                                requirement,
                            }),
                    );
                }
                // `c·k` is a product: solving it for the quotient needs its
                // other factor, the divisor, nonzero (L1), though the divisor's
                // own requirement asks more of it.
                Def::Defining(d, Part::Quotient) => {
                    if let Some(c) = sys.divisions[d.0].divisor
                        && sys.term(c).bt == BindingTime::Parameter
                    {
                        out.push(Condition {
                            unknown: Unknown::Part(*d, Part::Quotient),
                            requirement: Requirement {
                                at: sys.term(c).at.clone(),
                                operand: Operand::Term(c),
                                membership: Membership::rat_ne_0(),
                                guards: vec![],
                                bt: BindingTime::Parameter,
                            },
                        });
                    }
                }
                _ => {}
            }
        }
        out.sort_by(|a, b| a.requirement.at.cmp(&b.requirement.at));
        out
    }

    /// The block conditions: the blocks whose coefficients are known at
    /// instantiate and whose determinant is not a nonzero constant, in the
    /// order of their first equations' paths.
    ///
    /// ```
    /// use dimsolve::{
    ///     determine::{
    ///         Determination,
    ///         determine,
    ///         implemented_profile,
    ///     },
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
    /// let blocks: Vec<Vec<String>> = r
    ///     .block_conditions(&sys)
    ///     .iter()
    ///     .map(|b| b.paths(&sys).iter().map(|p| p.to_string()).collect())
    ///     .collect();
    /// assert_eq!(blocks, [["accepts.a[0]", "accepts.a[1]"]]);
    /// ```
    pub fn block_conditions(
        &self,
        sys: &System,
    ) -> Vec<&Block> {
        let mut out: Vec<&Block> = self
            .blocks
            .iter()
            .map(|b| b.as_ref())
            .filter(|b| b.condition)
            .collect();
        out.sort_by(|a, b| {
            sys.equation_at(a.equations[0])
                .cmp(sys.equation_at(b.equations[0]))
        });
        out
    }
}

/// A profile this implementation doesn't determine at.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unsupported(pub Profile);

impl fmt::Display for Unsupported {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        write!(
            f,
            "profile {} is beyond this implementation's profile {}",
            self.0,
            implemented_profile()
        )
    }
}

impl std::error::Error for Unsupported {}

/// Determines a system at a profile.
///
/// # Errors
///
/// [`Unsupported`] when the profile is beyond [`implemented_profile`].
///
/// ```
/// use dimsolve::{
///     determine::{
///         Determination,
///         implemented_profile,
///         try_determine,
///     },
///     read::read_case,
///     resolve::resolve_case,
/// };
///
/// let case = read_case(
///     "contract: {for_some: {b: {domain: int}, w: {domain: int}}, rules: {wide: [$eq, w, [$mul, 2, b]]}, accepts: {x: [b, b]}}",
/// )
/// .unwrap();
/// let sys = resolve_case(&case).unwrap().system;
/// let Determination::Solvable(r) = try_determine(&sys, &implemented_profile()).unwrap() else {
///     panic!()
/// };
/// assert_eq!(r.rounds.len(), 2);
/// assert_eq!(r.dim_checks.len(), 1);
/// ```
pub fn try_determine(
    sys: &System,
    profile: &Profile,
) -> Result<Determination, Unsupported> {
    if !profile.within(&implemented_profile()) {
        return Err(Unsupported(profile.clone()));
    }
    Ok(rounds(sys, profile.level()))
}

/// Determines a system at a profile; the panicking half of [`try_determine`].
///
/// # Panics
///
/// With [`try_determine`]'s error, when the profile is beyond
/// [`implemented_profile`].
pub fn determine(
    sys: &System,
    profile: &Profile,
) -> Determination {
    try_determine(sys, profile).unwrap_or_else(|e| panic!("{e}"))
}

/// The level that introduces a term's operator, when it applies one: `$if` is
/// L4, as its condition's relation is at most.
fn term_level(kind: &TermKind) -> Option<Level> {
    match kind {
        TermKind::Op(op, _) => Some(op.level()),
        TermKind::If(..) => Some(Level::L4),
        TermKind::Num(_) | TermKind::Ref(_) => None,
    }
}

/// Whether the rounds are stuck above `level` on an equation
/// (`spec/levels.md`, What a level cuts): the highest level of the terms, and
/// of the relation, above `level` through which the equation reads an unbound
/// unknown. From L3 a term of an opened division reads its quotient or its
/// remainder, so the walk doesn't go into it; below L3, a term of a division
/// reads its dividend's variables, so a division over an unbound variable is
/// stuck at L3.
fn stuck_level(
    sys: &System,
    level: Level,
    relation: Option<Rel>,
    sides: &[TermId],
    unbound: &dyn Fn(Unknown) -> bool,
) -> Option<Level> {
    let opened = level >= Level::L3;
    let reads_unbound = |t: TermId| {
        if opened {
            sys.unknowns_read(t).into_iter().any(unbound)
        } else {
            sys.vars_read(t)
                .into_iter()
                .any(|v| unbound(Unknown::Var(v)))
        }
    };
    let mut stuck = None;
    if let Some(rel) = relation
        && rel.level() > level
        && sides.iter().copied().any(reads_unbound)
    {
        stuck = Some(rel.level());
    }
    let mut stack: Vec<TermId> = sides.to_vec();
    let mut seen = std::collections::BTreeSet::new();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        if let Some(l) = term_level(&sys.term(t).kind)
            && l > level
            && reads_unbound(t)
        {
            stuck = stuck.max(Some(l));
        }
        if opened && sys.writes(t).is_some() {
            continue;
        }
        match &sys.term(t).kind {
            TermKind::Num(_)
            | TermKind::Ref(NameRef::Var(_))
            | TermKind::Ref(NameRef::Param(_)) => {}
            TermKind::Ref(NameRef::Sym(s)) => stack.push(sys.syms[s.0].def),
            TermKind::Op(_, args) => stack.extend(args.iter().copied()),
            TermKind::If(r, a, b) => stack.extend([r.lhs, r.rhs, *a, *b]),
        }
    }
    stuck
}

/// The state of the rounds: each unknown's definition and round, and the
/// unknowns each round binds.
struct Rounds<'s> {
    sys: &'s System,
    defs: BTreeMap<Unknown, Def>,
    round_of: BTreeMap<Unknown, usize>,
    rounds: Vec<Vec<Unknown>>,
}

impl Rounds<'_> {
    /// Whether an unknown is bound in a round before `k`.
    fn before(
        &self,
        u: Unknown,
        k: usize,
    ) -> bool {
        self.round_of.get(&u).is_some_and(|r| *r < k)
    }

    fn is_bound(
        &self,
        u: Unknown,
    ) -> bool {
        self.round_of.contains_key(&u)
    }

    /// Binds an unknown in round `k`, the last round or the next.
    fn bind(
        &mut self,
        u: Unknown,
        def: Def,
        k: usize,
    ) {
        self.defs.insert(u, def);
        self.round_of.insert(u, k);
        if self.rounds.len() == k {
            self.rounds.push(Vec::new());
        }
        self.rounds[k].push(u);
    }

    /// Binds each division whose dividend is bound, and whose quotient and
    /// remainder are not, with its dividend, in round `k`, until none is left
    /// (`spec/levels.md`, L3, Reference determination).
    fn with_dividends(
        &mut self,
        k: usize,
    ) {
        loop {
            let ready: Vec<DivId> = (0..self.sys.divisions.len())
                .map(DivId)
                .filter(|d| {
                    !self.is_bound(Unknown::Part(*d, Part::Quotient))
                        && !self.is_bound(Unknown::Part(*d, Part::Remainder))
                        && self
                            .sys
                            .unknowns_read(self.sys.divisions[d.0].dividend)
                            .into_iter()
                            .all(|u| self.is_bound(u))
                })
                .collect();
            if ready.is_empty() {
                return;
            }
            for d in ready {
                for part in [Part::Quotient, Part::Remainder] {
                    self.bind(Unknown::Part(d, part), Def::WithDividend(d), k);
                }
            }
        }
    }
}

/// The reference determination's rounds at a level (`spec/levels.md`, L0 to
/// L3).
///
/// Round 0 reads each variable from the first accepted dim, in path order,
/// that is the variable alone. Then L0's rounds run until one binds nothing:
/// each binds each variable still unbound that an equality rule can bind from
/// the unknowns bound in earlier rounds, from the first such rule in path
/// order, and, from L3, each variable that is the dividend alone of a defining
/// equation whose quotient and remainder are bound. From L1, one round of
/// inversion then binds each unknown still unbound that some equation defines
/// from the unknowns bound in earlier rounds, from the first such equation in
/// path order; and L0's rounds run again, and so on. From L2, when a round of
/// inversion binds nothing, a round of blocks binds the blocks that read only
/// their own unknowns ([`blocks_round`]); and L0's rounds run again, and so
/// on, until a round of blocks binds nothing.
///
/// A division whose dividend is bound, and whose quotient and remainder are
/// not, is bound with it, in the same round, at every level. At L3, when a
/// round of blocks binds nothing, the quotients and remainders not yet bound
/// join the variables as unknowns, with the defining equations among the
/// equations, and the rounds go on until a round of blocks binds nothing
/// again. Before they join, an equation that reads one defines nothing.
fn rounds(
    sys: &System,
    level: Level,
) -> Determination {
    let mut equations = sys.equations();
    if level >= Level::L3 {
        equations.extend(sys.defining_equations());
        equations.sort_by(|a, b| sys.equation_at(*a).cmp(sys.equation_at(*b)));
    }
    let mut used = vec![false; equations.len()];
    let mut st = Rounds {
        sys,
        defs: BTreeMap::new(),
        round_of: BTreeMap::new(),
        rounds: vec![Vec::new()],
    };
    let mut blocks: Vec<Arc<Block>> = Vec::new();
    let mut joined = false;

    // Round 0: direct reads, in path order.
    for (i, eq) in equations.iter().enumerate() {
        let Equation::Dim(d) = *eq else {
            continue;
        };
        if let Some(v) = sys.lone_var(sys.accepts[d.shape.0].dims[d.index].term)
            && !st.is_bound(Unknown::Var(v))
        {
            st.bind(Unknown::Var(v), Def::Dim(d), 0);
            used[i] = true;
        }
    }
    st.with_dividends(0);

    loop {
        // L0's rounds: a variable alone on one side of an equality rule, or of
        // a defining equation.
        loop {
            let k = st.rounds.len();
            for (i, eq) in equations.iter().enumerate() {
                if used[i] {
                    continue;
                }
                match *eq {
                    Equation::Rule(r) => {
                        let rel = &sys.rules[r.0].relation;
                        for (alone, side, other) in
                            [(Side::Lhs, rel.lhs, rel.rhs), (Side::Rhs, rel.rhs, rel.lhs)]
                        {
                            let Some(v) = sys.lone_var(side) else {
                                continue;
                            };
                            if !st.is_bound(Unknown::Var(v))
                                && sys
                                    .unknowns_read(other)
                                    .into_iter()
                                    .all(|u| st.before(u, k))
                            {
                                st.bind(Unknown::Var(v), Def::Rule { rule: r, alone }, k);
                                used[i] = true;
                                break;
                            }
                        }
                    }
                    Equation::Defining(d) => {
                        let division = &sys.divisions[d.0];
                        if let Some(v) = sys.lone_var(division.dividend)
                            && !division.negated
                            && !st.is_bound(Unknown::Var(v))
                            && st.before(Unknown::Part(d, Part::Quotient), k)
                            && st.before(Unknown::Part(d, Part::Remainder), k)
                        {
                            st.bind(Unknown::Var(v), Def::Dividend(d), k);
                            used[i] = true;
                        }
                    }
                    Equation::Dim(_) => {}
                }
            }
            if st.rounds.len() == k {
                break;
            }
            st.with_dividends(k);
        }
        if level < Level::L1 {
            break;
        }
        let candidate = |u: Unknown| match u {
            Unknown::Var(_) => true,
            Unknown::Part(..) => joined,
        };
        // One round of inversion.
        let k = st.rounds.len();
        for (i, eq) in equations.iter().enumerate() {
            if used[i] {
                continue;
            }
            let unbound: Vec<Unknown> = sys
                .equation_unknowns(*eq)
                .into_iter()
                .filter(|u| !st.before(*u, k))
                .collect();
            let [u] = unbound[..] else {
                continue;
            };
            if st.is_bound(u) || !candidate(u) {
                continue;
            }
            let def = match (*eq, u) {
                (Equation::Defining(d), Unknown::Part(e, part)) if d == e => {
                    Some(Def::Defining(d, part))
                }
                _ => try_define(sys, *eq, u, |x| st.before(x, k)).map(Def::Inverse),
            };
            if let Some(def) = def {
                st.bind(u, def, k);
                used[i] = true;
            }
        }
        if st.rounds.len() > k {
            st.with_dividends(k);
            continue;
        }
        if level < Level::L2 {
            break;
        }
        // One round of blocks, over the equations that read, among the
        // unknowns not bound, only candidates.
        let unknowns: Vec<Unknown> = all_unknowns(sys)
            .into_iter()
            .filter(|u| !st.is_bound(*u) && candidate(*u))
            .collect();
        let usable: Vec<bool> = equations
            .iter()
            .zip(&used)
            .map(|(eq, u)| {
                !u && sys
                    .equation_unknowns(*eq)
                    .into_iter()
                    .all(|x| st.is_bound(x) || candidate(x))
            })
            .collect();
        let bound = blocks_round(sys, &equations, &usable, &unknowns);
        if bound.is_empty() {
            let unbound_part = all_unknowns(sys)
                .into_iter()
                .any(|u| matches!(u, Unknown::Part(..)) && !st.is_bound(u));
            if level >= Level::L3 && !joined && unbound_part {
                joined = true;
                continue;
            }
            break;
        }
        let k = st.rounds.len();
        for (block, indices) in bound {
            let block = Arc::new(block);
            for i in indices {
                used[i] = true;
            }
            for u in &block.unknowns {
                st.bind(*u, Def::Block(block.clone()), k);
            }
            blocks.push(block);
        }
        st.with_dividends(k);
    }

    let unused = |pick: fn(Equation) -> bool| -> Vec<Equation> {
        equations
            .iter()
            .zip(&used)
            .filter(|(eq, u)| !**u && pick(**eq))
            .map(|(eq, _)| *eq)
            .collect()
    };
    let dim_checks: Vec<DimRef> = unused(|e| matches!(e, Equation::Dim(_)))
        .into_iter()
        .filter_map(|e| match e {
            Equation::Dim(d) => Some(d),
            _ => None,
        })
        .collect();
    let used_rules: Vec<RuleId> = equations
        .iter()
        .zip(&used)
        .filter_map(|(eq, u)| match eq {
            Equation::Rule(r) if *u => Some(*r),
            _ => None,
        })
        .collect();
    let mut rule_checks: Vec<RuleId> = (0..sys.rules.len())
        .map(RuleId)
        .filter(|r| !used_rules.contains(r))
        .collect();
    rule_checks.sort_by(|a, b| sys.rules[a.0].relation.at.cmp(&sys.rules[b.0].relation.at));

    // Every unknown left unbound, internal variables among them, and the
    // public variables and parts alone, which the under-determined part
    // considers.
    let left_unbound = |u: Unknown| match u {
        Unknown::Var(_) => !st.is_bound(u),
        Unknown::Part(..) => joined && !st.is_bound(u),
    };
    let unbound = |u: Unknown| match u {
        Unknown::Var(v) => sys.vars[v.0].witness == Witness::Public && left_unbound(u),
        Unknown::Part(..) => left_unbound(u),
    };
    let first_unbound = |pick: &dyn Fn(Unknown) -> bool| {
        sys.vars
            .iter()
            .enumerate()
            .filter(|(i, _)| pick(Unknown::Var(VarId(*i))))
            .map(|(_, v)| &v.at)
            .min()
    };
    let first_internal = first_unbound(&|u| left_unbound(u) && !unbound(u));
    if first_internal.is_some() || first_unbound(&unbound).is_some() {
        let left = unused(|_| true);
        if let Some((needs, at)) = stuck_above(sys, level, &left_unbound, &left) {
            return Determination::BeyondProfile {
                needs: Profile::of_level(needs),
                at: Some(at),
            };
        }
    }
    // Without `latent`, an internal variable left unbound is beyond profile,
    // decided before the under-determined part (`spec/levels.md`, `latent`).
    if let Some(at) = first_internal {
        return Determination::BeyondProfile {
            needs: Profile::new(level.max(Level::L2), [Extension::Latent]),
            at: Some(at.clone()),
        };
    }
    if let Some(at) = first_unbound(&unbound) {
        let left = unused(|_| true);
        let unknowns: Vec<Unknown> = all_unknowns(sys)
            .into_iter()
            .filter(|u| unbound(*u))
            .collect();
        // An L0 implementation can't tell an undetermined contract from one
        // that needs inversion.
        let (under, needs) = match level {
            Level::L0 => (vec![], Profile::of_level(Level::L1)),
            Level::L1 => (
                under_determined(sys, &unknowns, &left),
                Profile::of_level(Level::L2),
            ),
            _ => (
                under_determined_affine(sys, &unknowns, &left),
                Profile::new(level, [Extension::Monomial]),
            ),
        };
        if under.iter().any(|u| matches!(u, Unknown::Part(..))) {
            // A stride family, which only `propagate` may pin.
            return Determination::BeyondProfile {
                needs: Profile::new(level, [Extension::Propagate]),
                at: Some(at.clone()),
            };
        }
        if !under.is_empty() {
            let mut free: Vec<String> = under
                .iter()
                .filter_map(|u| match u {
                    Unknown::Var(v) => Some(sys.vars[v.0].name.clone()),
                    Unknown::Part(..) => None,
                })
                .collect();
            free.sort();
            return Determination::Undetermined { free };
        }
        return Determination::BeyondProfile {
            needs,
            at: Some(at.clone()),
        };
    }
    let defining_checks: Vec<DivId> = unused(|e| matches!(e, Equation::Defining(_)))
        .into_iter()
        .filter_map(|e| match e {
            Equation::Defining(d) => Some(d),
            _ => None,
        })
        .filter(|d| {
            !matches!(
                st.defs.get(&Unknown::Part(*d, Part::Quotient)),
                Some(Def::WithDividend(_))
            )
        })
        .collect();
    let mut take = |u: Unknown| st.defs.remove(&u).expect("every unknown is bound");
    let vars: Vec<Def> = (0..sys.vars.len())
        .map(|v| take(Unknown::Var(VarId(v))))
        .collect();
    let parts: Vec<[Def; 2]> = (0..sys.divisions.len())
        .map(|d| {
            [
                take(Unknown::Part(DivId(d), Part::Quotient)),
                take(Unknown::Part(DivId(d), Part::Remainder)),
            ]
        })
        .collect();
    Determination::Solvable(Reference {
        defs: Defs { vars, parts },
        rounds: st.rounds,
        dim_checks,
        rule_checks,
        defining_checks,
        blocks,
    })
}

/// Every unknown of a system, in unknown order: its variables, then its
/// divisions' quotients and remainders.
fn all_unknowns(sys: &System) -> Vec<Unknown> {
    (0..sys.vars.len())
        .map(|v| Unknown::Var(VarId(v)))
        .chain((0..sys.divisions.len()).flat_map(|d| {
            [
                Unknown::Part(DivId(d), Part::Quotient),
                Unknown::Part(DivId(d), Part::Remainder),
            ]
        }))
        .collect()
}

/// A round of blocks (`spec/levels.md`, L2): the affine equations among
/// `equations` that are `usable`, in path order, each kept when it raises
/// their rank in the unbound `unknowns`, the first basis; the
/// Dulmage–Mendelsohn decomposition of the basis and the unknowns, with an
/// edge wherever a coefficient is not 0; and each block of its well-determined
/// part, in block-lower-triangular order, whose equations read, among the
/// unknowns, only its own, where an equation reads each unknown that occurs in
/// it, whatever its coefficient. Each with the indices of its equations among
/// `equations`, in the order of their first equations' paths.
fn blocks_round(
    sys: &System,
    equations: &[Equation],
    usable: &[bool],
    unknowns: &[Unknown],
) -> Vec<(Block, Vec<usize>)> {
    let unbound = |v: Unknown| unknowns.contains(&v);
    let candidates: Vec<(usize, Affine)> = equations
        .iter()
        .enumerate()
        .filter(|(i, _)| usable[*i])
        .filter_map(|(i, eq)| affine_form(sys, *eq, unbound).map(|f| (i, f)))
        .collect();
    let (reads, kept) = basis_edges(sys, &candidates, unknowns);
    let d = dm::decompose(unknowns.len(), &reads);
    let mut out: Vec<(Block, Vec<usize>)> = d
        .blocks
        .into_iter()
        .filter(|b| {
            let own: Vec<Unknown> = b.unknowns.iter().map(|u| unknowns[*u]).collect();
            b.equations.iter().all(|e| {
                let eq = equations[candidates[kept[*e]].0];
                sys.equation_unknowns(eq)
                    .into_iter()
                    .all(|v| !unbound(v) || own.contains(&v))
            })
        })
        .map(|b| {
            let members: Vec<(Equation, Affine)> = b
                .equations
                .iter()
                .map(|e| {
                    let (i, f) = &candidates[kept[*e]];
                    (equations[*i], f.clone())
                })
                .collect();
            let indices = b.equations.iter().map(|e| candidates[kept[*e]].0).collect();
            let block = Block::new(
                sys,
                members,
                b.unknowns.iter().map(|u| unknowns[*u]).collect(),
            );
            (block, indices)
        })
        .collect();
    out.sort_by(|a, b| {
        sys.equation_at(a.0.equations[0])
            .cmp(sys.equation_at(b.0.equations[0]))
    });
    out
}

/// The first basis of affine forms over unknowns, and its edges: for each
/// equation kept, the unknowns whose coefficient is not 0, by index among
/// `unknowns`; and the index among `candidates` of each kept.
fn basis_edges(
    sys: &System,
    candidates: &[(usize, Affine)],
    unknowns: &[Unknown],
) -> (Vec<Vec<usize>>, Vec<usize>) {
    let mut c = Coefficients::new(sys);
    let forms: Vec<&Affine> = candidates.iter().map(|(_, f)| f).collect();
    let kept = basis(&mut c, &forms, unknowns);
    let kept_forms: Vec<&Affine> = kept.iter().map(|k| forms[*k]).collect();
    let reads = c
        .rows(&kept_forms, unknowns)
        .expect("an affine form's coefficients have values")
        .iter()
        .map(|row| {
            row.iter()
                .enumerate()
                .filter(|(_, x)| !x.is_zero())
                .map(|(j, _)| j)
                .collect()
        })
        .collect();
    (reads, kept)
}

/// The unknowns of the under-determined part, at L1: of the
/// Dulmage–Mendelsohn decomposition of the equations that define none and the
/// unknowns left, with an edge wherever an equation reads an unknown
/// (`spec/levels.md`, L1). In unknown order.
fn under_determined(
    sys: &System,
    unknowns: &[Unknown],
    equations: &[Equation],
) -> Vec<Unknown> {
    let reads: Vec<Vec<usize>> = equations
        .iter()
        .map(|eq| reads_among(sys, *eq, unknowns))
        .collect();
    let mut out: Vec<Unknown> = dm::decompose(unknowns.len(), &reads)
        .under
        .into_iter()
        .map(|u| unknowns[u])
        .collect();
    out.sort();
    out
}

/// The unknowns of the under-determined part, from L2: of the
/// Dulmage–Mendelsohn decomposition of the first basis of the affine
/// equations that define none, with an edge wherever a coefficient is not 0,
/// and the other equations that define none, with an edge wherever one reads
/// an unknown. In unknown order.
fn under_determined_affine(
    sys: &System,
    unknowns: &[Unknown],
    equations: &[Equation],
) -> Vec<Unknown> {
    let unbound = |v: Unknown| unknowns.contains(&v);
    let mut candidates: Vec<(usize, Affine)> = Vec::new();
    let mut others: Vec<Vec<usize>> = Vec::new();
    for (i, eq) in equations.iter().enumerate() {
        match affine_form(sys, *eq, unbound) {
            Some(f) => candidates.push((i, f)),
            None => others.push(reads_among(sys, *eq, unknowns)),
        }
    }
    let (mut reads, _) = basis_edges(sys, &candidates, unknowns);
    reads.extend(others);
    let mut out: Vec<Unknown> = dm::decompose(unknowns.len(), &reads)
        .under
        .into_iter()
        .map(|u| unknowns[u])
        .collect();
    out.sort();
    out
}

/// The unknowns an equation reads, by index among `unknowns`.
fn reads_among(
    sys: &System,
    eq: Equation,
    unknowns: &[Unknown],
) -> Vec<usize> {
    sys.equation_unknowns(eq)
        .into_iter()
        .filter_map(|v| unknowns.iter().position(|u| *u == v))
        .collect()
}

/// Whether the rounds are stuck above `level` (`spec/levels.md`, What a level
/// cuts): whether an equation that defines no unknown, of the accepted dims,
/// the equality rules and the defining equations, reads an unbound unknown
/// through a term above the level. Gives the first such equation in path
/// order: the level it needs, and its path. A `let` definition always defines
/// its sym, so it is never such an equation: it counts through the equations
/// that read its sym. A comparison rule is not an equation: no level solves
/// from it, so it is never stuck.
fn stuck_above(
    sys: &System,
    level: Level,
    unbound: &dyn Fn(Unknown) -> bool,
    left: &[Equation],
) -> Option<(Level, Path)> {
    let equations = left.iter().filter_map(|eq| {
        let relation = match eq {
            Equation::Rule(r) => Some(sys.rules[r.0].relation.rel),
            _ => None,
        };
        let stuck = stuck_level(sys, level, relation, &sys.equation_terms(*eq), unbound)?;
        Some((stuck, sys.equation_at(*eq).clone()))
    });
    equations.min_by(|a, b| a.1.cmp(&b.1))
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;
    use crate::{
        read::read_case,
        resolve::resolve_case,
        system::ShapeId,
    };

    fn l0() -> Profile {
        Profile::of_level(Level::L0)
    }

    fn determination(text: &str) -> Determination {
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        determine(&sys, &l0())
    }

    fn rounds_at(
        text: &str,
        profile: &Profile,
    ) -> Vec<Vec<String>> {
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        match determine(&sys, profile) {
            Determination::Solvable(r) => r
                .rounds
                .iter()
                .map(|round| round.iter().map(|u| unknown_name(&sys, *u)).collect())
                .collect(),
            other => panic!("{other:?}"),
        }
    }

    /// An unknown's name: a variable's, or `k@P` and `m@P` for the quotient
    /// and the remainder of the division at `P`.
    fn unknown_name(
        sys: &System,
        u: Unknown,
    ) -> String {
        match u {
            Unknown::Var(v) => sys.vars[v.0].name.clone(),
            Unknown::Part(d, Part::Quotient) => format!("k@{}", sys.divisions[d.0].at),
            Unknown::Part(d, Part::Remainder) => format!("m@{}", sys.divisions[d.0].at),
        }
    }

    fn rounds(text: &str) -> Vec<Vec<String>> {
        rounds_at(text, &l0())
    }

    #[test]
    fn rounds_bind_from_earlier_rounds_only() {
        let text = "
contract:
  for_some: {b: {domain: int}, c: {domain: int}, n: {domain: int}, w: {domain: int}}
  let: {twice_n: [$mul, 2, n]}
  rules: {wide: [$eq, twice_n, w], half: [$eq, [$add, b, c], n], same: [$eq, w, [$mul, 2, [$add, b, c]]]}
  accepts: {x: [b, c, [$add, b, c]]}
";
        // `same` binds w in round 1, from b and c: it comes before `wide` in
        // path order, and `wide` reads n, which round 1 binds.
        assert_eq!(rounds(text), [vec!["b", "c"], vec!["n", "w"]]);
        let text = "
contract:
  for_some: {b: {domain: int}, n: {domain: int}, w: {domain: int}}
  let: {twice_n: [$mul, 2, n]}
  rules: {wide: [$eq, twice_n, w], half: [$eq, b, n]}
  accepts: {x: [b]}
";
        assert_eq!(rounds(text), [vec!["b"], vec!["n"], vec!["w"]]);
    }

    #[test]
    fn direct_reads_take_the_first_dim_in_path_order() {
        let sys = resolve_case(
            &read_case("contract: {for_some: {b: {domain: int}}, accepts: {x: [b, b, b, b, b, b, b, b, b, b, b]}}")
                .unwrap(),
        )
        .unwrap()
        .system;
        let Determination::Solvable(r) = determine(&sys, &l0()) else {
            panic!()
        };
        assert_eq!(
            r.defs.vars[0],
            Def::Dim(DimRef {
                shape: ShapeId(0),
                index: 0
            })
        );
        // x[10] comes before x[1], and x[2], in path order: `0` comes before
        // `]`.
        let checks: Vec<usize> = r.dim_checks.iter().map(|d| d.index).collect();
        assert_eq!(checks, [10, 1, 2, 3, 4, 5, 6, 7, 8, 9]);
    }

    fn beyond(text: &str) -> (Level, String) {
        match determination(text) {
            Determination::BeyondProfile {
                needs,
                at: Some(at),
            } => (needs.level(), at.to_string()),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn beyond_l0() {
        let unbound = determination(
            "contract: {for_some: {b: {domain: int}, h: {domain: int}, d: {domain: int}}, accepts: {a: [b, [$mul, h, 2], [$add, d, 1]]}}",
        );
        assert_eq!(
            unbound,
            Determination::BeyondProfile {
                needs: Profile::of_level(Level::L1),
                at: Some(Path::contract().key("for_some").key("d")),
            }
        );
        // `g` is named in no dim, so it is internal, and nothing binds it.
        let internal = determination(
            "contract: {for_some: {b: {domain: int}, g: {domain: int}}, accepts: {a: [b]}}",
        );
        assert_eq!(
            internal,
            Determination::BeyondProfile {
                needs: Profile::new(Level::L2, [Extension::Latent]),
                at: Some(Path::contract().key("for_some").key("g")),
            }
        );
    }

    #[test]
    fn the_rounds_bind_an_internal_variable_as_any_other() {
        // `gh` from t[0], then `gw` by inversion from t[1]: L1 needs no
        // `latent`.
        let text =
            "contract: {for_some: {b: {domain: int}, gh: {domain: int, ge: 1, witness: internal},
            gw: {domain: int, ge: 1, witness: internal}}, accepts: {t: [gh, [$mul, gh, gw], b]}}";
        let Determination::Solvable(r) = at_l1(text) else {
            panic!("solvable at L1")
        };
        assert_eq!(r.rounds.len(), 2);
        // At L0 `gw` is left unbound, and needs `latent`.
        assert!(matches!(
            determination(text),
            Determination::BeyondProfile { needs, .. } if needs.has(Extension::Latent)
        ));
    }

    #[test]
    fn an_internal_variable_left_unbound_comes_before_the_under_determined_part() {
        // `h` and `w` are public and under-determined; `g` is internal, read
        // by nothing, and unbound, so the contract is beyond profile, not
        // `undetermined`.
        let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}, g: {domain: int}},
            accepts: {a: [[$add, h, w]]}}";
        assert!(matches!(
            at_l1(text),
            Determination::BeyondProfile { needs, at: Some(at) }
                if needs.has(Extension::Latent) && at.to_string() == "for_some.g"
        ));
        // Without `g`, it is `undetermined`, and `free` holds public variables.
        let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, w]]}}";
        assert_eq!(
            at_l1(text),
            Determination::Undetermined {
                free: vec!["h".to_string(), "w".to_string()]
            }
        );
    }

    #[test]
    fn operators_above_l0_over_bound_values_are_checks() {
        // `$max`, `$div`, `$pow` and `$if` read only h and w, which round 0
        // binds: each dim that applies one is a check, as is the comparison
        // rule.
        let text = "
contract:
  for_some: {h: {domain: int}, w: {domain: int}}
  rules: {tall: [$ge, h, w], even: [$eq, 0, [$mod, w, 2]]}
  accepts: {x: [h, w, [$max, h, w], [$div, h, 4], [$pow, w, 2], [$if, [$gt, h, 4], [$sub, h, 4], 1]]}
  yields: {y: [[$abs, [$sub, h, w]], [$ceil, [$ratio, h, 3]]]}
";
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        let Determination::Solvable(r) = determine(&sys, &l0()) else {
            panic!()
        };
        assert_eq!(r.rounds.len(), 1);
        let checks: Vec<usize> = r.dim_checks.iter().map(|d| d.index).collect();
        assert_eq!(checks, [2, 3, 4, 5]);
        let rules: Vec<&str> = r
            .rule_checks
            .iter()
            .map(|id| sys.rules[id.0].name.as_str())
            .collect();
        assert_eq!(rules, ["even", "tall"]);
        // An equality rule binds a variable from a term above L0 over bound
        // values: it is evaluated forward, not inverted.
        let text = "
contract:
  for_some: {h: {domain: int}, w: {domain: int}}
  rules: {wide: [$eq, w, [$max, h, 2]]}
  accepts: {x: [h]}
";
        assert_eq!(rounds(text), [vec!["h"], vec!["w"]]);
    }

    #[test]
    fn stuck_above_l0_needs_the_level_of_the_term() {
        // h is read only through `$max`: the rounds are stuck on it.
        let stuck = "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {x: [w, [$max, h, w]]}}";
        assert_eq!(beyond(stuck), (Level::L4, "accepts.x[1]".to_string()));
        // Through `$pow`, inside a sym.
        let pow = "contract: {for_some: {h: {domain: int}}, let: {sq: [$pow, h, 2]}, accepts: {x: [[$add, sq, 1]]}}";
        assert_eq!(beyond(pow), (Level::L5, "accepts.x[0]".to_string()));
        // A comparison rule, the only rule that reads h, is a check, never
        // an equation: nothing is stuck, and h, public, needs L1.
        let rel = "contract: {for_some: {h: {domain: int, witness: public}, w: {domain: int}}, rules: {r: [$lt, h, w]}, accepts: {x: [w]}}";
        assert_eq!(beyond(rel), (Level::L1, "for_some.h".to_string()));
        // The first stuck equation in path order: L4 splits the `$abs`, which
        // binds w.
        let first = "contract: {for_some: {w: {domain: int}}, accepts: {x: [[$abs, [$sub, w, 4]], [$pow, w, 2]]}}";
        assert_eq!(beyond(first), (Level::L4, "accepts.x[0]".to_string()));
        // A term above L0 over bound values alone doesn't make it stuck: h
        // needs an inversion of `$mul`.
        let inversion = "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {x: [w, [$max, w, 2], [$mul, 2, h]]}}";
        assert_eq!(beyond(inversion), (Level::L1, "for_some.h".to_string()));
    }

    fn l1() -> Profile {
        Profile::of_level(Level::L1)
    }

    fn at_l1(text: &str) -> Determination {
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        determine(&sys, &l1())
    }

    #[test]
    fn l0_rounds_come_before_inversion() {
        // levels.md's example: twice binds x in an L0 round, though a[1] comes
        // first in path order and could be inverted for it.
        let text = "contract: {for_some: {b: {domain: int}, x: {domain: int}}, rules: {twice: [$eq, x, [$mul, 2, b]]}, accepts: {a: [b, [$add, x, b]]}}";
        assert_eq!(rounds_at(text, &l1()), [vec!["b"], vec!["x"]]);
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        let Determination::Solvable(r) = determine(&sys, &l1()) else {
            panic!()
        };
        assert_eq!(r.dim_checks.len(), 1);
        assert_eq!(r.dim_checks[0].index, 1);
        assert!(matches!(r.defs.vars[1], Def::Rule { .. }));
    }

    #[test]
    fn rounds_alternate_and_bind_from_earlier_rounds() {
        // inversion.yaml: b by a[0]; n by after, an L0 round; h and d by
        // inversion; s by inversion once d is bound, a round later.
        let text = "
contract:
  params: {tile: {domain: int}, pad: {domain: int, ge: 0}}
  for_some: {b: {domain: int, ge: 1}, h: {domain: int, ge: 1}, d: {domain: int, ge: 0}, n: {domain: int}, s: {domain: rat}}
  rules: {after: [$eq, n, [$add, b, 1]]}
  accepts: {a: [b, [$add, [$mul, h, tile], [$mul, 2, pad]], [$add, d, 1]], x: [[$sub, n, 1]], p: [[$mul, s, d]]}
instances: {}
";
        assert_eq!(
            rounds_at(text, &l1()),
            [vec!["b"], vec!["n"], vec!["h", "d"], vec!["s"]]
        );
        // At L0 it is beyond profile, needing L1.
        assert!(matches!(
            determination(text),
            Determination::BeyondProfile { needs, .. } if needs.level() == Level::L1
        ));
        // With no direct read, round 0 binds nothing, and the first round of
        // inversion is round 1.
        let text = "contract: {for_some: {h: {domain: rat}, n: {domain: rat}}, rules: {after: [$eq, n, [$add, h, 1]]}, accepts: {a: [[$mul, h, 2]]}}";
        assert_eq!(rounds_at(text, &l1()), [vec![], vec!["h"], vec!["n"]]);
    }

    #[test]
    fn the_first_defining_equation_in_path_order_defines() {
        let text = "contract: {for_some: {h: {domain: rat}}, rules: {r: [$eq, 4, [$mul, 2, h]]}, accepts: {b: [[$add, h, 1]], a: [[$sub, h, 1]]}}";
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        let Determination::Solvable(r) = determine(&sys, &l1()) else {
            panic!()
        };
        assert_eq!(
            sys.equation_at(r.defs.vars[0].equation().unwrap())
                .to_string(),
            "accepts.a[0]"
        );
        assert_eq!(r.dim_checks.len(), 1);
        assert_eq!(r.rule_checks.len(), 1);
    }

    #[test]
    fn undetermined_names_the_under_determined_part() {
        // h and w occur only in their sum; z, public, is defined from h by a
        // rule.
        let text = "contract: {for_some: {b: {domain: int}, h: {domain: int}, w: {domain: int}, z: {domain: int, witness: public}}, rules: {same: [$eq, z, h]}, accepts: {a: [b, [$add, h, w]]}}";
        assert_eq!(
            at_l1(text),
            Determination::Undetermined {
                free: vec!["h".into(), "w".into(), "z".into()]
            }
        );
        // A public variable read by no equation at all.
        let text = "contract: {for_some: {b: {domain: int}, g: {domain: int, witness: public}}, accepts: {a: [b]}}";
        assert_eq!(
            at_l1(text),
            Determination::Undetermined {
                free: vec!["g".into()]
            }
        );
        // With an under-determined part and a block, it is undetermined, with
        // the part's variables alone.
        let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}, u: {domain: int}, v: {domain: int}, z: {domain: int}}, accepts: {a: [[$add, h, w], [$sub, h, w], [$add, u, v, z]]}}";
        assert_eq!(
            at_l1(text),
            Determination::Undetermined {
                free: vec!["u".into(), "v".into(), "z".into()]
            }
        );
    }

    #[test]
    fn beyond_l1() {
        let needs = |text: &str| match at_l1(text) {
            Determination::BeyondProfile { needs, .. } => needs.level(),
            other => panic!("{other:?}"),
        };
        // A block of two equations.
        assert_eq!(
            needs(
                "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, w], [$sub, h, w]]}}"
            ),
            Level::L2
        );
        // An unknown that occurs twice in its equation.
        assert_eq!(
            needs("contract: {for_some: {h: {domain: int}}, accepts: {a: [[$add, h, h, 1]]}}"),
            Level::L2
        );
        // A quotient that must be 0: the rule never defines q.
        assert_eq!(
            needs(
                "contract: {for_some: {q: {domain: rat}}, rules: {r: [$eq, [$ratio, 6, q], 0]}, yields: {y: [1]}}"
            ),
            Level::L2
        );
        // Stuck on a term above L1, before the under-determined part.
        assert_eq!(
            needs(
                "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {x: [[$max, h, w]]}}"
            ),
            Level::L4
        );
    }

    #[test]
    fn a_contract_l0_solves_gets_the_same_determination_at_l1() {
        let text = "
contract:
  for_some: {b: {domain: int}, c: {domain: int}, n: {domain: int}, w: {domain: int}}
  let: {twice_n: [$mul, 2, n]}
  rules: {wide: [$eq, twice_n, w], half: [$eq, [$add, b, c], n], same: [$eq, w, [$mul, 2, [$add, b, c]]]}
  accepts: {x: [b, c, [$add, b, c]]}
";
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        assert_eq!(determine(&sys, &l0()), determine(&sys, &l1()));
    }

    /// What a round binds after the rounds before it, as the spec states it
    /// (`spec/levels.md`, L0 and L1): when an L0 round binds something, its
    /// rules, each variable from the first rule in path order with it alone
    /// on one side and only earlier variables on the other; and otherwise a
    /// round of inversion, each variable from the first equation in path order
    /// that defines it from earlier variables.
    fn next_round(
        sys: &System,
        defs: &[Option<Def>],
    ) -> Vec<(VarId, Equation)> {
        let used: Vec<Equation> = defs.iter().flatten().filter_map(Def::equation).collect();
        let earlier = |v: VarId| defs[v.0].is_some();
        let bound = |u: Unknown| matches!(u, Unknown::Var(v) if earlier(v));
        let mut out: Vec<(VarId, Equation)> = Vec::new();
        for eq in sys.equations() {
            let Equation::Rule(r) = eq else { continue };
            if used.contains(&eq) {
                continue;
            }
            let rel = &sys.rules[r.0].relation;
            for (side, other) in [(rel.lhs, rel.rhs), (rel.rhs, rel.lhs)] {
                if let Some(v) = sys.lone_var(side)
                    && !earlier(v)
                    && !out.iter().any(|(w, _)| *w == v)
                    && sys.vars_read(other).into_iter().all(earlier)
                {
                    out.push((v, eq));
                    break;
                }
            }
        }
        if !out.is_empty() {
            return out;
        }
        for eq in sys.equations() {
            if used.contains(&eq) {
                continue;
            }
            let unbound: Vec<Unknown> = sys
                .equation_unknowns(eq)
                .into_iter()
                .filter(|v| !bound(*v))
                .collect();
            if let [Unknown::Var(v)] = unbound[..]
                && !out.iter().any(|(w, _)| *w == v)
                && try_define(sys, eq, Unknown::Var(v), bound).is_some()
            {
                out.push((v, eq));
            }
        }
        out
    }

    proptest! {
        /// The order of the defining equations follows the reference
        /// determination: round 0 reads directly, L0's rounds come first, and
        /// each round of inversion only when an L0 round would bind nothing;
        /// each variable is defined from the first such equation in path
        /// order, from variables of earlier rounds alone; and the rounds stop
        /// only when neither binds anything.
        #[test]
        fn the_order_of_definitions_follows_the_reference(text in crate::testing::case()) {
            let Ok(case) = read_case(&text) else { return Ok(()) };
            let Ok(resolved) = resolve_case(&case) else { return Ok(()) };
            let sys = resolved.system;
            let Determination::Solvable(r) = determine(&sys, &l1()) else { return Ok(()) };
            let var = |u: &Unknown| match u {
                Unknown::Var(v) => *v,
                Unknown::Part(..) => unreachable!("the generator writes no division"),
            };
            let mut defs: Vec<Option<Def>> = vec![None; sys.vars.len()];
            for d in r.rounds[0].iter().map(var) {
                prop_assert!(matches!(r.defs.vars[d.0], Def::Dim(_)));
                defs[d.0] = Some(r.defs.vars[d.0].clone());
            }
            for round in &r.rounds[1..] {
                let expected = next_round(&sys, &defs);
                let got: Vec<(VarId, Equation)> =
                    round.iter().map(var).map(|v| (v, r.defs.vars[v.0].equation().unwrap())).collect();
                prop_assert_eq!(&got, &expected, "{}", text);
                for v in round.iter().map(var) {
                    prop_assert!(r.defs.vars[v.0].reads(&sys).iter().map(var).all(|w| defs[w.0].is_some()));
                }
                for v in round.iter().map(var) {
                    defs[v.0] = Some(r.defs.vars[v.0].clone());
                }
            }
            prop_assert!(next_round(&sys, &defs).is_empty());
        }

        /// A contract that L1 solves gets the same determination at L2.
        #[test]
        fn l2_determines_every_l1_solvable_contract_as_l1(
            text in prop_oneof![crate::testing::case(), crate::testing::blocks()],
        ) {
            let Ok(case) = read_case(&text) else { return Ok(()) };
            let Ok(resolved) = resolve_case(&case) else { return Ok(()) };
            let sys = resolved.system;
            let at_l1 = determine(&sys, &l1());
            if matches!(at_l1, Determination::Solvable(_)) {
                prop_assert_eq!(determine(&sys, &Profile::of_level(Level::L2)), at_l1);
            }
        }

        /// The witness marks don't change what the rounds bind: with every
        /// variable public, and with the marks resolve gives, a contract is
        /// solvable at a level in both or in neither, with the same
        /// determination.
        #[test]
        fn the_rounds_bind_internal_variables_as_public_ones(
            text in prop_oneof![
                crate::testing::case(),
                crate::testing::blocks(),
                crate::testing::quasi(),
            ],
            level in prop::sample::select(vec![Level::L0, Level::L1, Level::L2, Level::L3]),
        ) {
            let Ok(case) = read_case(&text) else { return Ok(()) };
            let Ok(resolved) = resolve_case(&case) else { return Ok(()) };
            let sys = resolved.system;
            let mut public = sys.clone();
            for v in &mut public.vars {
                v.witness = Witness::Public;
            }
            let profile = Profile::of_level(level);
            let marked = determine(&sys, &profile);
            let all_public = determine(&public, &profile);
            if matches!(marked, Determination::Solvable(_))
                || matches!(all_public, Determination::Solvable(_))
            {
                prop_assert_eq!(&all_public, &marked, "{}", text);
            }
        }

        /// A contract that L0 solves gets the same determination at L1.
        #[test]
        fn l1_determines_every_l0_solvable_contract_as_l0(text in crate::testing::case()) {
            let Ok(case) = read_case(&text) else { return Ok(()) };
            let Ok(resolved) = resolve_case(&case) else { return Ok(()) };
            let sys = resolved.system;
            let at_l0 = determine(&sys, &l0());
            if matches!(at_l0, Determination::Solvable(_)) {
                prop_assert_eq!(determine(&sys, &l1()), at_l0);
            }
        }
    }

    fn l2() -> Profile {
        Profile::of_level(Level::L2)
    }

    fn l3() -> Profile {
        Profile::of_level(Level::L3)
    }

    #[test]
    fn l3_binds_a_division_s_parts_then_its_dividend() {
        // The spec's examples (`spec/levels.md`, L3, Reference determination).
        let k = "k@accepts.a[0]";
        let m = "m@accepts.a[0]";
        assert_eq!(
            rounds_at(
                "contract: {for_some: {h: {domain: int}}, accepts: {a: [[$div, h, 32], [$mod, h, 32]]}}",
                &l3()
            ),
            [vec![], vec![k, m], vec!["h"]]
        );
        assert_eq!(
            rounds_at(
                "contract: {for_some: {h: {domain: int}}, accepts: {a: [h, [$div, h, 32]]}}",
                &l3()
            ),
            [vec!["h", "k@accepts.a[1]", "m@accepts.a[1]"]]
        );
        // The quotient by a[0], then h by a[1], which reads it, and the
        // remainder by the defining equation.
        assert_eq!(
            rounds_at(
                "contract: {for_some: {h: {domain: int}}, accepts: {a: [[$div, h, 4], [$add, h, [$div, h, 4]]]}}",
                &l3()
            ),
            [vec![], vec![k], vec!["h"], vec![m]]
        );
    }

    #[test]
    fn a_stride_left_by_l3_needs_propagate() {
        let sys = resolve_case(
            &read_case("contract: {for_some: {h: {domain: int}}, accepts: {a: [[$div, h, 32]]}}")
                .unwrap(),
        )
        .unwrap()
        .system;
        let Determination::BeyondProfile { needs, .. } = determine(&sys, &l3()) else {
            panic!()
        };
        assert_eq!(needs.level(), Level::L3);
        assert_eq!(
            needs.extensions().collect::<Vec<_>>(),
            [Extension::Propagate]
        );
        // The parts bind h, and then a[0] binds w; with v as well, the
        // under-determined part holds variables alone: undetermined, as at L2.
        let sys = resolve_case(
            &read_case(
                "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$add, h, w], [$div, h, 2], [$mod, h, 2]]}}",
            )
            .unwrap(),
        )
        .unwrap()
        .system;
        assert!(matches!(determine(&sys, &l3()), Determination::Solvable(_)));
        let sys = resolve_case(
            &read_case(
                "contract: {for_some: {h: {domain: int}, w: {domain: int}, v: {domain: int}}, accepts: {a: [[$add, h, w, v], [$div, h, 2], [$mod, h, 2]]}}",
            )
            .unwrap(),
        )
        .unwrap()
        .system;
        assert_eq!(
            determine(&sys, &l3()),
            Determination::Undetermined {
                free: vec!["v".into(), "w".into()]
            }
        );
    }

    fn at_l2(text: &str) -> Determination {
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        determine(&sys, &l2())
    }

    /// Each block's equations' paths and unknowns' names, in the order bound.
    fn blocks_at_l2(text: &str) -> Vec<(Vec<String>, Vec<String>)> {
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        let Determination::Solvable(r) = determine(&sys, &l2()) else {
            panic!("not solvable: {text}")
        };
        r.blocks
            .iter()
            .map(|b| {
                (
                    b.paths(&sys).iter().map(|p| p.to_string()).collect(),
                    b.unknowns.iter().map(|u| unknown_name(&sys, *u)).collect(),
                )
            })
            .collect()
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
    fn a_round_of_blocks_comes_when_inversion_binds_nothing() {
        // blocks.yaml: the basis is a[0], a[1], p[1] and sum; a[2] adds no
        // rank, and p[0] is not affine while n is unbound. The block of a[0]
        // and a[1] reads only h and w, so binds them; sum reads them too, so
        // waits for L0's next round; then p[0] and p[1] are a block.
        assert_eq!(
            rounds_at(BLOCKS, &l2()),
            [vec![], vec!["h", "w"], vec!["n"], vec!["s", "t"]]
        );
        assert_eq!(
            blocks_at_l2(BLOCKS),
            [
                (
                    vec!["accepts.a[0]".to_string(), "accepts.a[1]".to_string()],
                    vec!["h".to_string(), "w".to_string()]
                ),
                (
                    vec!["accepts.p[0]".to_string(), "accepts.p[1]".to_string()],
                    vec!["s".to_string(), "t".to_string()]
                ),
            ]
        );
        let sys = resolve_case(&read_case(BLOCKS).unwrap()).unwrap().system;
        let Determination::Solvable(r) = determine(&sys, &l2()) else {
            panic!()
        };
        let checks: Vec<String> = r
            .dim_checks
            .iter()
            .map(|d| sys.accepts[d.shape.0].dims[d.index].at.to_string())
            .collect();
        assert_eq!(checks, ["accepts.a[2]"]);
        assert!(r.rule_checks.is_empty());
        // At L1 it is beyond the profile.
        assert!(matches!(
            determine(&sys, &l1()),
            Determination::BeyondProfile { needs, .. } if needs.level() == Level::L2
        ));
    }

    #[test]
    fn blocks_bind_in_block_lower_triangular_order() {
        // {a[0], a[1]} binds h and w; {a[2], a[3]} reads h too, so it binds
        // u and v in the next round of blocks.
        let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}, u: {domain: int}, v: {domain: int}},
                     accepts: {a: [[$add, h, w], [$sub, h, w], [$add, h, u, v], [$sub, u, v]]}}";
        assert_eq!(
            rounds_at(text, &l2()),
            [vec![], vec!["h", "w"], vec!["u", "v"]]
        );
        // Two independent blocks bind in one round.
        let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}, u: {domain: int}, v: {domain: int}},
                     accepts: {a: [[$add, u, v], [$add, h, w], [$sub, h, w], [$sub, u, v]]}}";
        assert_eq!(rounds_at(text, &l2()), [vec![], vec!["u", "v", "h", "w"]]);
    }

    #[test]
    fn an_equation_reads_a_variable_whatever_its_coefficient() {
        // l2/reads: a[1] reads h, with a coefficient of 0, so no block binds
        // w before h, nor h before w.
        let text =
            "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}},
                     accepts: {a: [[$add, h, [$mul, k, w]], [$add, w, [$mul, 0, h], 1]]}}\ninstances: {}";
        assert_eq!(
            at_l2(text),
            Determination::BeyondProfile {
                needs: Profile::new(Level::L2, [Extension::Monomial]),
                at: Some(Path::contract().key("for_some").key("h")),
            }
        );
        // Once h is bound, a[1] binds w.
        let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}},
                     accepts: {a: [h, [$add, w, [$mul, 0, h], 1]]}}";
        assert_eq!(rounds_at(text, &l2()), [vec!["h"], vec!["w"]]);
    }

    #[test]
    fn a_coefficient_with_no_value_takes_no_block() {
        // l2/zero-divisor: w's coefficient in a[0] is 1/(k - k).
        let text =
            "contract: {params: {k: {domain: int}}, for_some: {h: {domain: rat}, w: {domain: rat}},
                     accepts: {a: [[$add, h, [$ratio, w, [$sub, k, k]]], [$sub, h, w]]}}\ninstances: {}";
        assert!(matches!(
            at_l2(text),
            Determination::BeyondProfile { needs, .. } if needs == Profile::new(Level::L2, [Extension::Monomial])
        ));
    }

    #[test]
    fn a_block_of_one_is_what_l1_cannot_invert() {
        // repeated.yaml: d by inversion; h, which occurs twice, and t, whose
        // coefficient is 1 + 1/d, each a block of one.
        let text = "contract: {for_some: {h: {domain: int}, d: {domain: rat}, t: {domain: rat}},
                     accepts: {a: [[$add, h, h, 1], [$add, d, 1], [$add, t, [$ratio, t, d]]]}}";
        assert_eq!(rounds_at(text, &l2()), [vec![], vec!["d"], vec!["h", "t"]]);
        assert_eq!(blocks_at_l2(text).len(), 2);
        // A sym named twice is two occurrences.
        let text = "contract: {for_some: {h: {domain: rat}}, let: {s: [$mul, 3, h]}, accepts: {a: [[$sub, s, h]]}}";
        assert_eq!(rounds_at(text, &l2()), [vec![], vec!["h"]]);
    }

    #[test]
    fn the_basis_is_taken_in_path_order() {
        // Of a sum and its double, the first in path order is in the basis,
        // and the other is a check.
        for dims in [
            "[[$add, h, w], [$mul, 2, [$add, h, w]], [$sub, h, w]]",
            "[[$mul, 2, [$add, h, w]], [$add, h, w], [$sub, h, w]]",
        ] {
            let text = format!(
                "contract: {{for_some: {{h: {{domain: rat}}, w: {{domain: rat}}}}, accepts: {{a: {dims}}}}}"
            );
            assert_eq!(
                blocks_at_l2(&text),
                [(
                    vec!["accepts.a[0]".to_string(), "accepts.a[2]".to_string()],
                    vec!["h".to_string(), "w".to_string()]
                )]
            );
        }
    }

    #[test]
    fn under_determined_at_l2_is_by_rank() {
        // rank.yaml: a[1] is twice a[0], so the basis is a[0] and a[2], in
        // three unknowns. L1, which sees only which variables each equation
        // reads, finds a perfect matching.
        let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}, z: {domain: int}},
                     accepts: {a: [[$add, h, w, z], [$mul, 2, [$add, h, w, z]], [$sub, h, w]]}}";
        assert_eq!(
            at_l2(text),
            Determination::Undetermined {
                free: vec!["h".into(), "w".into(), "z".into()]
            }
        );
        assert!(matches!(at_l1(text), Determination::BeyondProfile { .. }));
        // A coefficient of a constant 0 is no edge.
        let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$mul, 0, h], w]}}";
        assert_eq!(
            at_l2(text),
            Determination::Undetermined {
                free: vec!["h".into()]
            }
        );
        // An equation that is not affine still counts, by what it reads:
        // product.yaml is beyond the profile, needing monomial.
        let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$mul, h, w], [$add, h, w]]}}";
        assert_eq!(
            at_l2(text),
            Determination::BeyondProfile {
                needs: Profile::new(Level::L2, [Extension::Monomial]),
                at: Some(Path::contract().key("for_some").key("h")),
            }
        );
        // An L1-undetermined contract may leave more free at L2, by rank.
        let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}, u: {domain: int}, v: {domain: int}},
                     accepts: {a: [[$add, h, w], [$mul, 2, [$add, h, w]], [$add, u, v]]}}";
        assert_eq!(
            at_l1(text),
            Determination::Undetermined {
                free: vec!["u".into(), "v".into()]
            }
        );
        assert_eq!(
            at_l2(text),
            Determination::Undetermined {
                free: vec!["h".into(), "u".into(), "v".into(), "w".into()]
            }
        );
    }

    #[test]
    fn stuck_above_l2() {
        // h is read only through `$div`, above L2.
        let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {x: [[$div, h, 2], w]}}";
        assert!(matches!(
            at_l2(text),
            Determination::BeyondProfile { needs, .. } if needs.level() == Level::L3
        ));
        // Once a block binds h, the division is bound with it, and the `$div`
        // is evaluated forward: a check.
        let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {x: [[$div, h, 2], [$add, h, w], [$sub, h, w]]}}";
        assert_eq!(
            rounds_at(text, &l2()),
            [vec![], vec!["h", "w", "k@accepts.x[0]", "m@accepts.x[0]"]]
        );
    }

    #[test]
    fn higher_profiles_are_unsupported() {
        let sys = resolve_case(&read_case("contract: {for_some: {}, yields: {y: [1]}}").unwrap())
            .unwrap()
            .system;
        assert!(try_determine(&sys, &Profile::of_level(Level::L4)).is_err());
        assert!(try_determine(&sys, &Profile::of_level(Level::L3)).is_ok());
    }
}
