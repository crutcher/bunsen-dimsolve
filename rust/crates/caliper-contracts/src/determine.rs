//! Stage 3, determine: the reference determination, at L0 to L5.
//!
//! Determine decides, from structure alone, whether the contract is within the
//! profile, and which equation defines each variable (`spec/stages.md`,
//! determine; `spec/levels.md`, L0 to L5). At L0 a variable is bound only by a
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
//! L4 splits piecewise terms ([`crate::piece`]). When the rounds are stuck,
//! with no under-determined part, the first piecewise term in path order that
//! reads an unknown not yet bound, and that an equation defining nothing
//! reads, is split: there is a [`Case`] for each of its pieces, in which the
//! term is that piece, with the piece's guards as checks
//! ([`Case::guards`]), and the rounds go on in each. A piece with a guard
//! false of constants has no case, and a guard true of constants is not among
//! its case's; when one piece is left, the term is that piece, and no split is
//! made. The cases form a tree, and a solvable determination ([`Solved`])
//! holds its leaves, in case order. A determination that splits nothing has
//! one case, with no choices.
//!
//! L5 adds powers to L1's rounds of inversion: a step through `$pow` is an
//! exact root, with the unknown in the base, or an exact log, with the
//! unknown in the exponent ([`crate::invert::power_requirement`]).
//!
//! A level cuts only the determination (`spec/levels.md`, What a level cuts):
//! every operator and relation, whatever its level, may appear wherever forward
//! evaluation reaches it from values already bound, and an equation that reads
//! one over bound values alone is a check. So `x: [h, w, [$max, h, w]]` is
//! solved at L0, with `x₂` a check.
//!
//! An internal variable ([`Witness::Internal`]) is an unknown as a public one
//! is, and the rounds bind it where they can; only its value is never given
//! back. Without the `latent` extension, a contract whose rounds and splits
//! leave an internal variable unbound is beyond profile, needing the level and
//! `latent` (`spec/levels.md`, `latent`). With it, after every split the level
//! performs, the first equation in path order that has a node over internal
//! variables alone on one side seals it ([`crate::latent`]), and the rounds go
//! on: a seal takes a round of its own. The internal variables left unbound
//! are then left out of what follows; one that an observable reads other than
//! through a sealed node makes the determination `undetermined`, and each
//! sealed node needs an existence condition that `latent` decides, or the
//! determination is beyond profile. Each internal variable left unbound is
//! [`Def::Latent`] in its case.
//!
//! When the rounds and splits leave an unknown unbound, the determination is
//! beyond profile when an equation that defines no variable reads an unbound
//! one through a term above the level: it needs that term's level. Otherwise,
//! without `latent`, it is beyond profile when an internal variable is
//! unbound. Otherwise, at
//! L0, which can't tell an undetermined contract from one that needs
//! inversion, it needs L1 (`spec/format.md`, The determination's outcome).
//! From L1 it is `undetermined` when the Dulmage–Mendelsohn decomposition of
//! what is left has an under-determined part, whose variables are `free`; and
//! beyond profile when it has none: at L1 needing L2, and from L2 needing
//! `monomial`, or more. From L3, an under-determined part that holds a
//! quotient or a remainder is a stride family, beyond profile, needing
//! `propagate`; and at L4 so is a case, after a split, left with an
//! under-determined part: undetermined is decided before any split.
//!
//! An inversion is admitted on the assumption that its equation is one-to-one
//! in the unknown, and a block on the assumption that it is nonsingular. Where
//! that depends on parameter values, the reference publishes it as a
//! determinacy [`Condition`], or a block condition
//! ([`Reference::block_conditions`]); after a split, with the guards of the
//! splits before it ([`Case::when_of`]).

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
        Evaluator,
        Side,
    },
    expr::Rel,
    invert::try_define,
    membership::{
        Membership,
        Witness,
    },
    path::Path,
    piece::{
        Piece,
        is_piecewise,
        pieces,
        with_piece,
    },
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
        Guard,
        GuardSide,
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

/// The profile this implementation determines at: L5, with `latent`.
///
/// ```
/// use caliper_contracts::{
///     determine::implemented_profile,
///     profile::Level,
/// };
///
/// assert_eq!(implemented_profile().level(), Level::L5);
/// ```
pub fn implemented_profile() -> Profile {
    Profile::new(Level::L5, [Extension::Latent])
}

/// The determination's outcome.
#[derive(Clone, Debug, PartialEq)]
pub enum Determination {
    /// The parameters and the accepted shapes determine every variable,
    /// public and internal, in each case.
    Solvable(Solved),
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

/// A solvable determination: its cases, in case order (`spec/levels.md`,
/// L4). A determination that splits nothing has one case, with no choices.
#[derive(Clone, Debug, PartialEq)]
pub struct Solved {
    /// The cases, in case order: by their choices, each split's pieces in
    /// their order.
    pub cases: Vec<Case>,
}

impl Solved {
    /// The reference of a determination that splits nothing; `None` when it
    /// splits.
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
    /// let solved = |text: &str| {
    ///     let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
    ///     let Determination::Solvable(s) =
    ///         determine(&sys, &implemented_profile())
    ///     else {
    ///         panic!()
    ///     };
    ///     s
    /// };
    /// assert!(
    ///     solved("contract: {for_some: {w: {domain: int}}, accepts: {x: [w]}}")
    ///         .unsplit()
    ///         .is_some()
    /// );
    /// let split = solved(
    ///     "contract: {for_some: {w: {domain: int}}, accepts: {x: [[$abs, w]]}}",
    /// );
    /// assert!(split.unsplit().is_none());
    /// assert_eq!(split.cases.len(), 2);
    /// ```
    pub fn unsplit(&self) -> Option<&Reference> {
        match &self.cases[..] {
            [c] if c.choices.is_empty() => Some(&c.reference),
            _ => None,
        }
    }

    /// The piecewise term where some cases part: the term of the first split
    /// whose pieces they don't all choose alike, along the choices they
    /// share. `None` for fewer than two cases.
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
    /// let case = read_case(
    ///     "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$abs, h], [$abs, w]]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let Determination::Solvable(s) = determine(&sys, &implemented_profile()) else {
    ///     panic!()
    /// };
    /// assert_eq!(s.cases.len(), 4);
    /// let at = |picked: &[usize]| s.parting(picked).map(|p| p.to_string());
    /// assert_eq!(at(&[0, 1]).as_deref(), Some("accepts.a[1]"));
    /// assert_eq!(at(&[1, 2, 3]).as_deref(), Some("accepts.a[0]"));
    /// assert_eq!(at(&[2]), None);
    /// ```
    pub fn parting(
        &self,
        picked: &[usize],
    ) -> Option<&Path> {
        let [first, rest @ ..] = picked else {
            return None;
        };
        if rest.is_empty() {
            return None;
        }
        let first = &self.cases[*first];
        for (j, choice) in first.choices.iter().enumerate() {
            let alike = rest.iter().all(|c| {
                self.cases[*c]
                    .choices
                    .get(j)
                    .is_some_and(|o| o.term == choice.term && o.piece == choice.piece)
            });
            if !alike {
                return Some(&choice.at);
            }
        }
        None
    }
}

/// One piece chosen at a split: the piecewise term, its path, the piece's
/// index among its pieces, and how many guards the piece adds to its case.
#[derive(Clone, Debug, PartialEq)]
pub struct Choice {
    /// The piecewise term.
    pub term: TermId,
    /// Its term path.
    pub at: Path,
    /// The piece's index, in the order of [`pieces`].
    pub piece: usize,
    /// How many of the case's guards the piece gives: its guards, less those
    /// true of constants.
    pub guards: usize,
}

/// A guard of a case: a piece's guard, a check in its case, which reports a
/// failure as `rule` at its piecewise term (`spec/levels.md`, L4).
#[derive(Clone, Debug, PartialEq)]
pub struct CaseGuard {
    /// The piecewise term's path.
    pub at: Path,
    /// The guard as written, over the contract's own terms: what a `when`
    /// writes.
    pub written: Guard,
    /// The guard over the case's system: a side that a later split makes a
    /// piece reads that piece.
    pub guard: Guard,
}

/// A case of the reference determination: the system as its splits make it,
/// with each split piecewise term its piece, its reference, its choices and
/// its guards, in split order.
#[derive(Clone, Debug, PartialEq)]
pub struct Case {
    /// The case's system: the contract's, with each term it splits replaced
    /// by its piece ([`System::replaced`]).
    pub system: Arc<System>,
    /// Which equation, or block, defines each unknown in the case.
    pub reference: Reference,
    /// The pieces chosen on the way to the case, in split order.
    pub choices: Vec<Choice>,
    /// The pieces' guards, in split order.
    pub guards: Vec<CaseGuard>,
    /// For each unknown, how many splits come before the round that binds it.
    pub bound_after: BTreeMap<Unknown, usize>,
}

impl Case {
    /// The guards of the splits before an unknown is bound: the `when` of its
    /// determinacy conditions (`spec/levels.md`, L4, Determinacy).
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
    /// // w is read directly; h through the `$if`, which splits once w is bound.
    /// let case = read_case(
    ///     "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}},
    ///                 accepts: {x: [w, [$if, [$gt, w, 0], [$mul, k, h], h]]}}
    /// instances: {}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let Determination::Solvable(s) = determine(&sys, &implemented_profile()) else {
    ///     panic!()
    /// };
    /// let (h, w) = (Unknown::Var(VarId(0)), Unknown::Var(VarId(1)));
    /// assert!(s.cases[0].when_of(w).is_empty());
    /// assert_eq!(s.cases[0].when_of(h).len(), 1);
    /// assert_eq!(s.cases[0].when_of(h)[0].at.to_string(), "accepts.x[1]");
    /// ```
    pub fn when_of(
        &self,
        u: Unknown,
    ) -> &[CaseGuard] {
        let splits = self.bound_after.get(&u).copied().unwrap_or(0);
        let n = self.choices[..splits].iter().map(|c| c.guards).sum();
        &self.guards[..n]
    }
}

/// A case's reference determination: which equation, or block, defines each
/// unknown, in which round, and the equations left over, which are checks.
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
    /// The requirement on an operand, with no guards: `rat_ne_0`, or from L5
    /// a power's requirement on its exponent or its base.
    pub requirement: Requirement,
}

impl Reference {
    /// The determinacy conditions of the defining equations, in the order of
    /// `at`: the requirements of the inversions, and, for a quotient that its
    /// defining equation gives, a parameter divisor's `rat_ne_0`.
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
    /// let case = read_case(
    ///     "contract: {params: {tile: {domain: int}}, for_some: {h: {domain: int}}, accepts: {a: [[$mul, h, tile]]}}\ninstances: {}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let Determination::Solvable(r) = determine(&sys, &implemented_profile()) else {
    ///     panic!()
    /// };
    /// let r = r.unsplit().expect("the determination splits nothing");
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
/// use caliper_contracts::{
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
/// let r = r.unsplit().expect("the determination splits nothing");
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
    Ok(rounds(sys, profile.level(), profile.has(Extension::Latent)))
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
        if !seen.insert(t) || sys.seal(t).is_some() {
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

/// A node of the case tree (`spec/levels.md`, L4): the system as the splits
/// on the way to it make it, each unknown's definition and round, the
/// unknowns each round binds, the equations that bind one, the blocks bound,
/// whether the quotients and remainders have joined the unknowns, and the
/// splits' choices and guards.
#[derive(Clone)]
struct Node {
    sys: Arc<System>,
    defs: BTreeMap<Unknown, Def>,
    round_of: BTreeMap<Unknown, usize>,
    rounds: Vec<Vec<Unknown>>,
    used: Vec<bool>,
    blocks: Vec<Arc<Block>>,
    joined: bool,
    choices: Vec<Choice>,
    guards: Vec<CaseGuard>,
    bound_after: BTreeMap<Unknown, usize>,
}

impl Node {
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
        self.bound_after.insert(u, self.choices.len());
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
        let sys = self.sys.clone();
        loop {
            let ready: Vec<DivId> = (0..sys.divisions.len())
                .map(DivId)
                .filter(|d| {
                    !self.is_bound(Unknown::Part(*d, Part::Quotient))
                        && !self.is_bound(Unknown::Part(*d, Part::Remainder))
                        && sys
                            .unknowns_read(sys.divisions[d.0].dividend)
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

/// The reference determination at a level (`spec/levels.md`, L0 to L5).
///
/// Round 0 reads each variable from the first accepted dim, in path order,
/// that is the variable alone; then the rounds run ([`run_rounds`]). When
/// they leave unknowns unbound, from L4, with no under-determined part, the
/// first piecewise term in path order that reads an unknown not yet bound,
/// and that an equation defining nothing reads, is split: in a case for each
/// of its pieces, the term is that piece, and the piece's guards are checks.
/// A piece with a guard false of constants is dropped, with its case, and
/// when one piece is left, the term is that piece, with no split. In each
/// case the rounds go on, and split again when they are stuck, so the cases
/// form a tree, in case order.
fn rounds(
    sys: &System,
    level: Level,
    latent: bool,
) -> Determination {
    let mut equations = sys.equations();
    if level >= Level::L3 {
        equations.extend(sys.defining_equations());
        equations.sort_by(|a, b| sys.equation_at(*a).cmp(sys.equation_at(*b)));
    }
    let mut root = Node {
        sys: Arc::new(sys.clone()),
        defs: BTreeMap::new(),
        round_of: BTreeMap::new(),
        rounds: vec![Vec::new()],
        used: vec![false; equations.len()],
        blocks: Vec::new(),
        joined: false,
        choices: Vec::new(),
        guards: Vec::new(),
        bound_after: BTreeMap::new(),
    };

    // Round 0: direct reads, in path order.
    for (i, eq) in equations.iter().enumerate() {
        let Equation::Dim(d) = *eq else {
            continue;
        };
        if let Some(v) = sys.lone_var(sys.accepts[d.shape.0].dims[d.index].term)
            && !root.is_bound(Unknown::Var(v))
        {
            root.bind(Unknown::Var(v), Def::Dim(d), 0);
            root.used[i] = true;
        }
    }
    root.with_dividends(0);

    let mut cases = Vec::new();
    match descend(&equations, level, latent, root, &mut cases) {
        Ok(()) => Determination::Solvable(Solved { cases }),
        Err(d) => d,
    }
}

/// Runs a node's rounds until they are stuck, then gives its case, splits it,
/// seals a node with `latent` and goes on, or gives the determination that
/// ends it: beyond profile, or undetermined.
fn descend(
    equations: &[Equation],
    level: Level,
    latent: bool,
    mut node: Node,
    out: &mut Vec<Case>,
) -> Result<(), Determination> {
    loop {
        run_rounds(equations, level, &mut node);
        let sys = node.sys.clone();
        if (0..sys.vars.len()).all(|v| node.is_bound(Unknown::Var(VarId(v)))) {
            out.push(finish(&sys, equations, node));
            return Ok(());
        }
        let (left, unknowns) = leftover(&sys, equations, &node);
        let under = match level {
            Level::L0 => vec![],
            Level::L1 => under_determined(&sys, &unknowns, &left),
            _ => under_determined_affine(&sys, &unknowns, &left),
        };
        if level >= Level::L4
            && under.is_empty()
            && let Some(t) = split_term(&sys, equations, &node.used, &|u| node.is_bound(u))
        {
            return split(equations, level, latent, &node, t, out);
        }
        // With `latent`, after every split the level performs, the first
        // equation in path order that seals a node binds it, and the rounds
        // go on.
        if latent
            && let Some((i, seal)) = crate::latent::seal(
                &sys,
                equations,
                &node.used,
                &|u| node.is_bound(u),
                node.rounds.len(),
            )
        {
            node.used[i] = true;
            node.rounds.push(Vec::new());
            node.sys = Arc::new(sys.with_seal(seal));
            continue;
        }
        return stuck(
            equations, level, latent, node, &left, &unknowns, &under, out,
        );
    }
}

/// The equations a node leaves unused, and the unknowns its under-determined
/// part considers: the public variables and, once they have joined, the
/// quotients and remainders, left unbound. Internal variables are left out
/// (`spec/levels.md`, L4, Undetermined; `latent`).
fn leftover(
    sys: &System,
    equations: &[Equation],
    node: &Node,
) -> (Vec<Equation>, Vec<Unknown>) {
    let left: Vec<Equation> = equations
        .iter()
        .zip(&node.used)
        .filter(|(_, u)| !**u)
        .map(|(eq, _)| *eq)
        .collect();
    let unknowns: Vec<Unknown> = all_unknowns(sys)
        .into_iter()
        .filter(|u| considered(sys, node, *u))
        .collect();
    (left, unknowns)
}

/// Whether an unknown left unbound is one that the under-determined part and
/// beyond profile consider: a public variable, or a quotient or a remainder
/// once they have joined.
fn considered(
    sys: &System,
    node: &Node,
    u: Unknown,
) -> bool {
    !node.is_bound(u)
        && match u {
            Unknown::Var(v) => sys.vars[v.0].witness == Witness::Public,
            Unknown::Part(..) => node.joined,
        }
}

/// What a node whose rounds, splits and seals bind nothing more, with
/// unknowns left unbound, gives (`spec/levels.md`, What a level cuts, L1 to
/// L4, `latent`): beyond profile when it is stuck on a term above the level;
/// without `latent`, beyond profile when an internal variable is left
/// unbound; then, for the public variables, quotients and remainders left,
/// beyond profile with a stride family or a case's family of values, which
/// `propagate` may pin, `undetermined` with an under-determined part, and
/// otherwise beyond profile. With `latent`, when only internal variables are
/// left, it is `undetermined` when one escapes, beyond profile when a sealed
/// node's existence isn't decided, and otherwise its case, with each sealed
/// node's existence condition.
#[allow(clippy::too_many_arguments)]
fn stuck(
    equations: &[Equation],
    level: Level,
    latent: bool,
    mut node: Node,
    left: &[Equation],
    unknowns: &[Unknown],
    under: &[Unknown],
    out: &mut Vec<Case>,
) -> Result<(), Determination> {
    let sys = node.sys.clone();
    let internal_left =
        |v: VarId| sys.vars[v.0].witness == Witness::Internal && !node.is_bound(Unknown::Var(v));
    let first_var = |pick: &dyn Fn(VarId) -> bool| {
        sys.vars
            .iter()
            .enumerate()
            .filter(|(i, _)| pick(VarId(*i)))
            .map(|(_, v)| v.at.clone())
            .min()
    };
    // Beyond profile considers internal variables left unbound only without
    // `latent`, which leaves them out.
    let unbound = |u: Unknown| match u {
        Unknown::Var(v) => !node.is_bound(u) && (!latent || !internal_left(v)),
        Unknown::Part(..) => node.joined && !node.is_bound(u),
    };
    if let Some((needs, at)) = stuck_above(&sys, level, &unbound, left) {
        return Err(Determination::BeyondProfile {
            needs: Profile::of_level(needs),
            at: Some(at),
        });
    }
    // Without `latent`, an internal variable left unbound is beyond profile,
    // decided before the under-determined part (`spec/levels.md`, `latent`).
    if !latent && let Some(at) = first_var(&internal_left) {
        return Err(Determination::BeyondProfile {
            needs: Profile::new(level.max(Level::L2), [Extension::Latent]),
            at: Some(at),
        });
    }
    let guards: Vec<&Guard> = node.guards.iter().map(|g| &g.guard).collect();
    let escaping = if latent {
        crate::latent::escaping(&sys, left, &guards, &internal_left)
    } else {
        vec![]
    };
    let name = |v: &VarId| sys.vars[v.0].name.clone();
    if !unknowns.is_empty() {
        let at = first_var(&|v| considered(&sys, &node, Unknown::Var(v)))
            .or_else(|| {
                unknowns.iter().find_map(|u| match u {
                    Unknown::Part(d, _) => Some(sys.divisions[d.0].at.clone()),
                    Unknown::Var(_) => None,
                })
            })
            .expect("an unknown is left unbound");
        // A stride family, or, after a split, a case's family of values,
        // which only `propagate` may pin.
        if under.iter().any(|u| matches!(u, Unknown::Part(..)))
            || (!under.is_empty() && !node.choices.is_empty())
        {
            return Err(Determination::BeyondProfile {
                needs: Profile::new(level, [Extension::Propagate]),
                at: Some(at),
            });
        }
        if !under.is_empty() {
            let mut free: Vec<String> = under
                .iter()
                .filter_map(|u| match u {
                    Unknown::Var(v) => Some(name(v)),
                    Unknown::Part(..) => None,
                })
                .chain(escaping.iter().map(name))
                .collect();
            free.sort();
            free.dedup();
            return Err(Determination::Undetermined { free });
        }
        // An L0 implementation can't tell an undetermined contract from one
        // that needs inversion.
        let needs = match level {
            Level::L0 => Profile::of_level(Level::L1),
            Level::L1 => Profile::of_level(Level::L2),
            _ => Profile::new(level, [Extension::Monomial]),
        };
        return Err(Determination::BeyondProfile {
            needs,
            at: Some(at),
        });
    }
    // Only internal variables are left unbound, with `latent`.
    if !escaping.is_empty() {
        return Err(Determination::Undetermined {
            free: escaping.iter().map(name).collect(),
        });
    }
    match crate::latent::existence(&sys, &internal_left) {
        Ok(conditions) => {
            let mut sealed = (*sys).clone();
            for (seal, membership) in sealed.seals.iter_mut().zip(conditions) {
                let bt = crate::latent::existence_time(&sys, seal);
                seal.existence = Some(Requirement {
                    at: seal.at.clone(),
                    operand: seal.node,
                    membership,
                    guards: vec![],
                    bt,
                });
            }
            node.sys = Arc::new(sealed);
            let sys = node.sys.clone();
            out.push(finish(&sys, equations, node));
            Ok(())
        }
        Err(at) => Err(Determination::BeyondProfile {
            needs: Profile::new(level, [Extension::Latent]),
            at: Some(at),
        }),
    }
}

/// Splits a node at a piecewise term: a child for each of its pieces whose
/// guards are not false of constants, each descended in turn, in the order
/// of the pieces. A guard true of constants is left out of the case's
/// guards, as a requirement's is (`spec/stages.md`, resolve). When one piece
/// is left, no split is made: the term is that piece, with no choice and no
/// guards, and the node descends as it is.
fn split(
    equations: &[Equation],
    level: Level,
    latent: bool,
    node: &Node,
    t: TermId,
    out: &mut Vec<Case>,
) -> Result<(), Determination> {
    let sys = &node.sys;
    let at = sys.term(t).at.clone();
    let left: Vec<(usize, Piece, Vec<Guard>)> = pieces(sys, t)
        .expect("a split term is piecewise")
        .into_iter()
        .enumerate()
        .filter_map(|(index, piece)| {
            let mut ev = Evaluator::constant(sys);
            let decided: Vec<Option<bool>> = piece.guards.iter().map(|g| ev.guard(g).0).collect();
            if decided.contains(&Some(false)) {
                return None;
            }
            let kept = piece
                .guards
                .iter()
                .zip(decided)
                .filter(|(_, d)| d.is_none())
                .map(|(g, _)| g.clone())
                .collect();
            Some((index, piece, kept))
        })
        .collect();
    let one = left.len() == 1;
    for (index, piece, kept) in left {
        let (case_sys, by) = with_piece(sys, t, piece.value);
        let mut child = node.clone();
        child.sys = Arc::new(case_sys);
        // Earlier guards that name the term read its piece too.
        for g in &mut child.guards {
            for side in [&mut g.guard.lhs, &mut g.guard.rhs] {
                if *side == GuardSide::Term(t) {
                    *side = GuardSide::Term(by);
                }
            }
        }
        if !one {
            child.choices.push(Choice {
                term: t,
                at: at.clone(),
                piece: index,
                guards: kept.len(),
            });
            child.guards.extend(kept.into_iter().map(|g| CaseGuard {
                at: at.clone(),
                written: g.clone(),
                guard: g,
            }));
        }
        descend(equations, level, latent, child, out)?;
    }
    Ok(())
}

/// The term to split, when the rounds are stuck (`spec/levels.md`, L4): the
/// first piecewise term in path order that reads an unknown not yet bound,
/// and that an equation defining nothing reads, directly or through syms. A
/// term of an opened division reads its quotient or its remainder, so the
/// search doesn't go into it: its dividend is read through its defining
/// equation.
fn split_term(
    sys: &System,
    equations: &[Equation],
    used: &[bool],
    is_bound: &dyn Fn(Unknown) -> bool,
) -> Option<TermId> {
    let mut seen = std::collections::BTreeSet::new();
    let mut found: Option<TermId> = None;
    for (eq, _) in equations.iter().zip(used).filter(|(_, u)| !**u) {
        let mut stack = sys.equation_terms(*eq);
        while let Some(t) = stack.pop() {
            if !seen.insert(t) || sys.writes(t).is_some() || sys.seal(t).is_some() {
                continue;
            }
            let term = sys.term(t);
            if is_piecewise(&term.kind)
                && sys.unknowns_read(t).into_iter().any(|u| !is_bound(u))
                && found.is_none_or(|f| term.at < sys.term(f).at)
            {
                found = Some(t);
            }
            match &term.kind {
                TermKind::Num(_)
                | TermKind::Ref(NameRef::Var(_))
                | TermKind::Ref(NameRef::Param(_)) => {}
                TermKind::Ref(NameRef::Sym(s)) => stack.push(sys.syms[s.0].def),
                TermKind::Op(_, args) => stack.extend(args.iter().copied()),
                TermKind::If(r, a, b) => stack.extend([r.lhs, r.rhs, *a, *b]),
            }
        }
    }
    found
}

/// A node whose rounds bind every unknown, as its case: the equations that
/// define nothing are its checks.
fn finish(
    sys: &Arc<System>,
    equations: &[Equation],
    node: Node,
) -> Case {
    let unused = |pick: fn(Equation) -> bool| -> Vec<Equation> {
        equations
            .iter()
            .zip(&node.used)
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
        .zip(&node.used)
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
    let defining_checks: Vec<DivId> = unused(|e| matches!(e, Equation::Defining(_)))
        .into_iter()
        .filter_map(|e| match e {
            Equation::Defining(d) => Some(d),
            _ => None,
        })
        .filter(|d| {
            !matches!(
                node.defs.get(&Unknown::Part(*d, Part::Quotient)),
                Some(Def::WithDividend(_))
            )
        })
        .collect();
    let Node {
        mut defs,
        rounds,
        blocks,
        choices,
        guards,
        bound_after,
        ..
    } = node;
    // An unknown left unbound is an internal variable, or a quotient or a
    // remainder of a division over one (`latent`).
    let mut take = |u: Unknown| defs.remove(&u).unwrap_or(Def::Latent);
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
    Case {
        system: sys.clone(),
        reference: Reference {
            defs: Defs { vars, parts },
            rounds,
            dim_checks,
            rule_checks,
            defining_checks,
            blocks,
        },
        choices,
        guards,
        bound_after,
    }
}

/// The rounds of a node (`spec/levels.md`, L0 to L3), from what it has bound,
/// until a round of blocks binds nothing.
///
/// L0's rounds run until one binds nothing: each binds each variable still
/// unbound that an equality rule can bind from the unknowns bound in earlier
/// rounds, from the first such rule in path order, and, from L3, each
/// variable that is the dividend alone of a defining equation whose quotient
/// and remainder are bound. From L1, one round of inversion then binds each
/// unknown still unbound that some equation defines from the unknowns bound
/// in earlier rounds, from the first such equation in path order; and L0's
/// rounds run again, and so on. From L2, when a round of inversion binds
/// nothing, a round of blocks binds the blocks that read only their own
/// unknowns ([`blocks_round`]); and L0's rounds run again, and so on, until a
/// round of blocks binds nothing.
///
/// A division whose dividend is bound, and whose quotient and remainder are
/// not, is bound with it, in the same round, at every level. At L3, when a
/// round of blocks binds nothing, the quotients and remainders not yet bound
/// join the variables as unknowns, with the defining equations among the
/// equations, and the rounds go on until a round of blocks binds nothing
/// again. Before they join, an equation that reads one defines nothing.
fn run_rounds(
    equations: &[Equation],
    level: Level,
    node: &mut Node,
) {
    let sys = node.sys.clone();
    let sys = sys.as_ref();
    loop {
        // L0's rounds: a variable alone on one side of an equality rule, or of
        // a defining equation.
        loop {
            let k = node.rounds.len();
            for (i, eq) in equations.iter().enumerate() {
                if node.used[i] {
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
                            if !node.is_bound(Unknown::Var(v))
                                && sys
                                    .unknowns_read(other)
                                    .into_iter()
                                    .all(|u| node.before(u, k))
                            {
                                node.bind(Unknown::Var(v), Def::Rule { rule: r, alone }, k);
                                node.used[i] = true;
                                break;
                            }
                        }
                    }
                    Equation::Defining(d) => {
                        let division = &sys.divisions[d.0];
                        if let Some(v) = sys.lone_var(division.dividend)
                            && !division.negated
                            && !node.is_bound(Unknown::Var(v))
                            && node.before(Unknown::Part(d, Part::Quotient), k)
                            && node.before(Unknown::Part(d, Part::Remainder), k)
                        {
                            node.bind(Unknown::Var(v), Def::Dividend(d), k);
                            node.used[i] = true;
                        }
                    }
                    Equation::Dim(_) => {}
                }
            }
            if node.rounds.len() == k {
                break;
            }
            node.with_dividends(k);
        }
        if level < Level::L1 {
            break;
        }
        let joined = node.joined;
        let candidate = |u: Unknown| match u {
            Unknown::Var(_) => true,
            Unknown::Part(..) => joined,
        };
        // One round of inversion.
        let k = node.rounds.len();
        for (i, eq) in equations.iter().enumerate() {
            if node.used[i] {
                continue;
            }
            let unbound: Vec<Unknown> = sys
                .equation_unknowns(*eq)
                .into_iter()
                .filter(|u| !node.before(*u, k))
                .collect();
            let [u] = unbound[..] else {
                continue;
            };
            if node.is_bound(u) || !candidate(u) {
                continue;
            }
            let def = match (*eq, u) {
                (Equation::Defining(d), Unknown::Part(e, part)) if d == e => {
                    Some(Def::Defining(d, part))
                }
                _ => try_define(sys, *eq, u, level, |x| node.before(x, k)).map(Def::Inverse),
            };
            if let Some(def) = def {
                node.bind(u, def, k);
                node.used[i] = true;
            }
        }
        if node.rounds.len() > k {
            node.with_dividends(k);
            continue;
        }
        if level < Level::L2 {
            break;
        }
        // One round of blocks, over the equations that read, among the
        // unknowns not bound, only candidates.
        let unknowns: Vec<Unknown> = all_unknowns(sys)
            .into_iter()
            .filter(|u| !node.is_bound(*u) && candidate(*u))
            .collect();
        let usable: Vec<bool> = equations
            .iter()
            .zip(&node.used)
            .map(|(eq, u)| {
                !u && sys
                    .equation_unknowns(*eq)
                    .into_iter()
                    .all(|x| node.is_bound(x) || candidate(x))
            })
            .collect();
        let bound = blocks_round(sys, equations, &usable, &unknowns);
        if bound.is_empty() {
            let unbound_part = all_unknowns(sys)
                .into_iter()
                .any(|u| matches!(u, Unknown::Part(..)) && !node.is_bound(u));
            if level >= Level::L3 && !node.joined && unbound_part {
                node.joined = true;
                continue;
            }
            break;
        }
        let k = node.rounds.len();
        for (block, indices) in bound {
            let block = Arc::new(block);
            for i in indices {
                node.used[i] = true;
            }
            for u in &block.unknowns {
                node.bind(*u, Def::Block(block.clone()), k);
            }
            node.blocks.push(block);
        }
        node.with_dividends(k);
    }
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
                .unsplit()
                .expect("the determination splits nothing")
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
        let r = r.unsplit().expect("the determination splits nothing");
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
        let r = r.unsplit().expect("the determination splits nothing");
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
        let r = r.unsplit().expect("the determination splits nothing");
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

    #[test]
    fn l5_inverts_powers_in_l1_s_round() {
        let l5 = Profile::of_level(Level::L5);
        // levels.md's example: h by a root of a[0], n by a log of a[1], both
        // in the round of inversion.
        let text = "contract: {for_some: {h: {domain: int, ge: 1}, n: {domain: int}}, accepts: {a: [[$pow, h, 2], [$pow, 2, n]]}}";
        assert_eq!(rounds_at(text, &l5), [vec![], vec!["h", "n"]]);
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        assert!(matches!(
            determine(&sys, &Profile::of_level(Level::L4)),
            Determination::BeyondProfile { needs, .. } if needs.level() == Level::L5
        ));
        // h's sign isn't known: the exponent 2 fails the root's requirement,
        // and nothing else binds h.
        let unsigned = "contract: {for_some: {h: {domain: int}}, accepts: {a: [[$pow, h, 2]]}}";
        let sys = resolve_case(&read_case(unsigned).unwrap()).unwrap().system;
        assert_eq!(
            determine(&sys, &l5),
            Determination::BeyondProfile {
                needs: Profile::new(Level::L5, [Extension::Monomial]),
                at: Some(Path::contract().key("for_some").key("h")),
            }
        );
        // A parameter exponent: a determinacy condition, with the root's
        // requirement.
        let param = "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}}, accepts: {a: [[$pow, h, k]]}}\ninstances: {}";
        let sys = resolve_case(&read_case(param).unwrap()).unwrap().system;
        let Determination::Solvable(r) = determine(&sys, &l5) else {
            panic!()
        };
        let r = r.unsplit().expect("the determination splits nothing");
        let conditions: Vec<String> = r
            .conditions(&sys)
            .iter()
            .map(|c| format!("{} {}", c.requirement.at, c.requirement.membership))
            .collect();
        assert_eq!(
            conditions,
            ["accepts.a[0].$pow[1] {domain: int, mod: 2, rem: 1}"]
        );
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
        let r = r.unsplit().expect("the determination splits nothing");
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
        let r = r.unsplit().expect("the determination splits nothing");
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
                && try_define(sys, eq, Unknown::Var(v), Level::L1, bound).is_some()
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
            let r = r.unsplit().expect("the determination splits nothing");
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
            level in prop::sample::select(vec![Level::L0, Level::L1, Level::L2, Level::L3, Level::L4]),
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
                // The cases' systems differ in the variables' witnesses alone.
                let cases = |d: &Determination| match d {
                    Determination::Solvable(s) => Ok(s
                        .cases
                        .iter()
                        .map(|c| (c.reference.clone(), c.choices.clone(), c.bound_after.clone()))
                        .collect::<Vec<_>>()),
                    other => Err(format!("{other:?}")),
                };
                prop_assert_eq!(cases(&all_public), cases(&marked), "{}", text);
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
        let r = r.unsplit().expect("the determination splits nothing");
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
        let r = r.unsplit().expect("the determination splits nothing");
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
        // levels/l2/zero_coefficient_cycle: a[1] reads h, with a coefficient of
        // 0, so no block binds w before h, nor h before w.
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

    fn l4() -> Profile {
        Profile::of_level(Level::L4)
    }

    /// Each case's choices, as `path:piece`, and its rounds.
    fn cases_at_l4(text: &str) -> Vec<(Vec<String>, Vec<Vec<String>>)> {
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        match determine(&sys, &l4()) {
            Determination::Solvable(s) => s
                .cases
                .iter()
                .map(|c| {
                    let choices = c
                        .choices
                        .iter()
                        .map(|x| format!("{}:{}", x.at, x.piece))
                        .collect();
                    let rounds = c
                        .reference
                        .rounds
                        .iter()
                        .map(|round| round.iter().map(|u| unknown_name(&sys, *u)).collect())
                        .collect();
                    (choices, rounds)
                })
                .collect(),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn a_stuck_solve_splits_the_first_piecewise_term_in_path_order() {
        let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {x: [[$abs, h], [$max, w, [$mul, 2, w]]]}}";
        // Below L4 it is beyond the profile, at the first piecewise term.
        assert!(matches!(
            determine(&resolve_case(&read_case(text).unwrap()).unwrap().system, &l3()),
            Determination::BeyondProfile { needs, at: Some(at) }
                if needs.level() == Level::L4 && at.to_string() == "accepts.x[0]"
        ));
        // At L4, the abs splits first, and its piece binds h; then, in each
        // of its cases, the max splits, and its piece binds w.
        let s = |v: &[&str]| v.iter().map(|x| x.to_string()).collect::<Vec<_>>();
        let rounds = vec![vec![], s(&["h"]), s(&["w"])];
        assert_eq!(
            cases_at_l4(text),
            [
                (s(&["accepts.x[0]:0", "accepts.x[1]:0"]), rounds.clone()),
                (s(&["accepts.x[0]:0", "accepts.x[1]:1"]), rounds.clone()),
                (s(&["accepts.x[0]:1", "accepts.x[1]:0"]), rounds.clone()),
                (s(&["accepts.x[0]:1", "accepts.x[1]:1"]), rounds),
            ]
        );
    }

    #[test]
    fn a_piece_whose_guard_is_false_of_constants_is_no_case() {
        // [$gt, 2, 0] is true of constants: the else branch is dropped, and
        // with one piece left there is no split: the term is the then branch.
        let text = "contract: {for_some: {h: {domain: int}}, accepts: {x: [[$if, [$gt, 2, 0], [$add, h, 1], h]]}}";
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        let Determination::Solvable(s) = determine(&sys, &l4()) else {
            panic!()
        };
        assert_eq!(s.cases.len(), 1);
        assert!(s.cases[0].choices.is_empty());
        assert!(s.cases[0].guards.is_empty());
        let r = s.unsplit().expect("one piece left is no split");
        assert_eq!(r.rounds, [vec![], vec![Unknown::Var(VarId(0))]]);
    }

    #[test]
    fn a_term_with_one_piece_left_is_no_split_for_the_under_determined_part() {
        // The $if is its then piece, [$mul, h, w]: with no split made, h and
        // w left under-determined are undetermined, not a case's family of
        // values that needs propagate.
        let text = "contract: {for_some: {h: {domain: rat}, w: {domain: rat}},
                    accepts: {x: [[$if, [$gt, 2, 1], [$add, h, w], h]]}}";
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        assert_eq!(
            determine(&sys, &l4()),
            Determination::Undetermined {
                free: vec!["h".into(), "w".into()]
            }
        );
    }

    #[test]
    fn a_guard_true_of_constants_is_left_out_of_its_piece_s() {
        // [$max, 2, 1, v]: the piece 1 has 1 > 2, false of constants, and is
        // dropped; the piece 2 has 2 >= 1, true of constants, left out, and
        // 2 >= v; the piece v has v > 2 and v > 1.
        let text =
            "contract: {for_some: {v: {domain: int}}, accepts: {x: [[$add, v, [$max, 2, 1, v]]]}}";
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        let Determination::Solvable(s) = determine(&sys, &l4()) else {
            panic!()
        };
        let guards: Vec<Vec<String>> = s
            .cases
            .iter()
            .map(|c| {
                c.guards
                    .iter()
                    .map(|g| sys.print_guard(&g.written))
                    .collect()
            })
            .collect();
        assert_eq!(
            guards,
            [
                vec!["[$ge, 2, v]".to_string()],
                vec!["[$gt, v, 2]".to_string(), "[$gt, v, 1]".to_string()]
            ]
        );
        assert_eq!(
            s.cases
                .iter()
                .map(|c| c.choices[0].piece)
                .collect::<Vec<_>>(),
            [0, 2]
        );
    }

    #[test]
    fn a_term_that_reads_only_bound_unknowns_is_not_split() {
        // After h is read, the max reads only bound unknowns: a check.
        let text = "contract: {for_some: {h: {domain: int}}, accepts: {x: [h, [$max, h, 3]]}}";
        assert_eq!(rounds_at(text, &l4()), [vec!["h"]]);
    }

    #[test]
    fn undetermined_is_decided_before_any_split() {
        // w is read by no equation: undetermined, whatever the abs.
        let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {x: [[$abs, h]]}, yields: {y: [w]}}";
        assert_eq!(
            determine(
                &resolve_case(&read_case(text).unwrap()).unwrap().system,
                &l4()
            ),
            Determination::Undetermined {
                free: vec!["w".into()]
            }
        );
    }

    #[test]
    fn a_case_left_with_an_under_determined_part_needs_propagate() {
        // In the max's second piece, the constant, h is read by nothing.
        let text = "contract: {for_some: {h: {domain: int}}, accepts: {x: [[$max, h, 3]]}}";
        assert!(matches!(
            determine(&resolve_case(&read_case(text).unwrap()).unwrap().system, &l4()),
            Determination::BeyondProfile { needs, .. }
                if needs.level() == Level::L4 && needs.has(Extension::Propagate)
        ));
    }

    #[test]
    fn a_determinacy_condition_carries_the_guards_of_its_case() {
        let text =
            "contract: {params: {k: {domain: int}}, for_some: {h: {domain: int}, w: {domain: int}},
                    accepts: {x: [[$abs, w], [$if, [$gt, w, 0], [$mul, k, h], h]]}}
instances: {}";
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        let Determination::Solvable(s) = determine(&sys, &l4()) else {
            panic!()
        };
        // The abs splits and binds w; then the if splits, and its piece binds
        // h: h's `when` is both splits' guards, w's the abs's alone.
        let (h, w) = (Unknown::Var(VarId(0)), Unknown::Var(VarId(1)));
        let printed = |gs: &[CaseGuard]| -> Vec<String> {
            gs.iter()
                .map(|g| format!("{}:{:?}", g.at, g.written.rel))
                .collect()
        };
        assert_eq!(s.cases.len(), 4);
        assert_eq!(printed(s.cases[0].when_of(w)), ["accepts.x[0]:Ge"]);
        assert_eq!(
            printed(s.cases[0].when_of(h)),
            ["accepts.x[0]:Ge", "accepts.x[1]:Gt"]
        );
        assert_eq!(
            printed(s.cases[3].when_of(h)),
            ["accepts.x[0]:Lt", "accepts.x[1]:Le"]
        );
    }

    #[test]
    fn higher_profiles_are_unsupported() {
        let sys = resolve_case(&read_case("contract: {for_some: {}, yields: {y: [1]}}").unwrap())
            .unwrap()
            .system;
        assert!(try_determine(&sys, &Profile::new(Level::L5, [Extension::Propagate])).is_err());
        assert!(try_determine(&sys, &Profile::new(Level::L2, [Extension::Monomial])).is_err());
        assert!(try_determine(&sys, &Profile::of_level(Level::L5)).is_ok());
        assert!(try_determine(&sys, &Profile::new(Level::L2, [Extension::Latent])).is_ok());
    }

    /// A determination at a level with `latent`.
    fn with_latent(
        text: &str,
        level: Level,
    ) -> Determination {
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        determine(&sys, &Profile::new(level, [Extension::Latent]))
    }

    /// Each sealed node of each case, as `at@round`, in the order sealed.
    fn seals(d: &Determination) -> Vec<Vec<String>> {
        let Determination::Solvable(s) = d else {
            panic!("solvable: {d:?}")
        };
        s.cases
            .iter()
            .map(|c| {
                c.system
                    .seals
                    .iter()
                    .map(|s| format!("{}@{}", s.at, s.round))
                    .collect()
            })
            .collect()
    }

    const GROUPS: &str =
        "gh: {domain: int_ge_1, witness: internal}, gw: {domain: int_ge_1, witness: internal},
        gd: {domain: int_ge_1, witness: internal}";

    #[test]
    fn a_seal_takes_a_round_of_its_own_one_node_at_a_time() {
        // Both t[0] and t[1] could seal: t[0] does, first in path order, and
        // t[1] in the next round.
        let text = format!(
            "contract: {{for_some: {{{GROUPS}}}, let: {{a: [$mul, gh, gw], c: [$mul, gh, gd]}}, accepts: {{t: [a, c]}}}}"
        );
        let d = with_latent(&text, Level::L5);
        assert_eq!(seals(&d), [["let.a@1", "let.c@2"]]);
        // At L2 the same.
        assert_eq!(seals(&with_latent(&text, Level::L2)), seals(&d));
    }

    #[test]
    fn the_rounds_go_on_after_a_seal() {
        // Once tokens is sealed, t[1] reads h alone, and inverts it.
        let text = format!(
            "contract: {{for_some: {{h: {{domain: int}}, {GROUPS}}}, let: {{tokens: [$mul, gh, gw]}},
                accepts: {{t: [tokens, [$mul, tokens, h]]}}}}"
        );
        let d = with_latent(&text, Level::L1);
        assert_eq!(seals(&d), [["let.tokens@1"]]);
        let Determination::Solvable(s) = &d else {
            panic!()
        };
        let r = &s.cases[0].reference;
        assert_eq!(r.rounds[2], [Unknown::Var(VarId(0))]);
        assert_eq!(r.defs.vars[1], Def::Latent);
        // Without `latent`, beyond profile, at the first internal variable.
        let sys = resolve_case(&read_case(&text).unwrap()).unwrap().system;
        assert!(matches!(
            determine(&sys, &Profile::of_level(Level::L5)),
            Determination::BeyondProfile { needs, at: Some(at) }
                if needs.has(Extension::Latent) && at.to_string() == "for_some.gd"
        ));
    }

    #[test]
    fn a_node_is_sealed_only_by_a_side_with_nothing_unbound_across() {
        // rules.r has the product alone on one side, but its other side reads
        // h, never bound: nothing is sealed, and h is left beyond profile.
        let text = format!(
            "contract: {{for_some: {{h: {{domain: int}}, {GROUPS}}}, rules: {{r: [$eq, [$mul, gh, gw], [$add, h, gd]]}},
                yields: {{y: [h]}}}}"
        );
        assert!(matches!(
            with_latent(&text, Level::L5),
            Determination::BeyondProfile { needs, at: Some(at) }
                if needs.has(Extension::Monomial) && at.to_string() == "for_some.h"
        ));
    }

    #[test]
    fn an_internal_variable_bound_by_the_rounds_needs_no_seal() {
        let text = format!(
            "contract: {{for_some: {{{GROUPS}}}, accepts: {{t: [gh, [$mul, gh, gw], gd]}}}}"
        );
        assert_eq!(
            seals(&with_latent(&text, Level::L1)),
            [Vec::<String>::new()]
        );
    }

    #[test]
    fn an_internal_variable_read_other_than_through_a_sealed_node_escapes() {
        let escapes = |extra: &str| {
            let text = format!(
                "contract: {{for_some: {{{GROUPS}}}, let: {{tokens: [$mul, gh, gw]}}, accepts: {{t: [tokens]}}, {extra}}}"
            );
            match with_latent(&text, Level::L5) {
                Determination::Undetermined { free } => free,
                d => panic!("undetermined: {d:?}"),
            }
        };
        assert_eq!(escapes("yields: {z: [[$add, gw, gh]]}"), ["gh", "gw"]);
        assert_eq!(escapes("rules: {small: [$lt, gh, 10]}"), ["gh"]);
        assert_eq!(
            escapes("requires: {r: {term: tokens, domain: int, le: 4, when: [[$lt, gw, 3]]}}"),
            ["gw"]
        );
        // Read only through tokens, nothing escapes; gd is read by nothing.
        let text = format!(
            "contract: {{for_some: {{{GROUPS}}}, let: {{tokens: [$mul, gh, gw]}}, accepts: {{t: [tokens]}},
                yields: {{z: [[$add, tokens, 1]]}}}}"
        );
        assert_eq!(seals(&with_latent(&text, Level::L5)), [["let.tokens@1"]]);
    }

    #[test]
    fn a_sealed_node_whose_existence_is_not_decided_is_beyond_profile_at_the_first() {
        let beyond = |lets: &str| match with_latent(
            &format!(
                "contract: {{for_some: {{{GROUPS}}}, let: {{{lets}}}, accepts: {{t: [b, a]}}}}"
            ),
            Level::L5,
        ) {
            Determination::BeyondProfile { needs, at } => {
                assert!(needs.has(Extension::Latent));
                at.map(|a| a.to_string())
            }
            d => panic!("beyond profile: {d:?}"),
        };
        // A quotient of internal variables is neither a product nor affine.
        assert_eq!(
            beyond("a: [$mul, gh, gw], b: [$ratio, gd, gh]").as_deref(),
            Some("let.a")
        );
        // An affine node may share no variable.
        assert_eq!(
            beyond("a: [$add, gh, gw], b: [$mul, gw, gd]").as_deref(),
            Some("let.a")
        );
        // A product with a constant factor isn't a product of variables.
        assert_eq!(
            beyond("a: [$mul, 2, gh, gw], b: gd").as_deref(),
            Some("let.a")
        );
    }

    #[test]
    fn a_defining_equation_seals_its_dividend() {
        // At L3 the parts of `(gh·gw) div 4` are read from t, and the
        // defining equation seals the product.
        let text = format!(
            "contract: {{for_some: {{{GROUPS}}}, accepts: {{t: [[$div, [$mul, gh, gw], 4], [$mod, [$mul, gh, gw], 4]], u: [gd]}}}}"
        );
        let d = with_latent(&text, Level::L3);
        let Determination::Solvable(s) = &d else {
            panic!("solvable: {d:?}")
        };
        let seal = &s.cases[0].system.seals[0];
        assert!(matches!(
            seal.source,
            crate::system::SealSource::Defining(_)
        ));
        assert_eq!(seal.at.to_string(), "accepts.t[0].$div[0]");
        assert_eq!(
            seal.existence.as_ref().map(|r| r.membership.clone()),
            Some(Membership::int_ge_1())
        );
    }

    #[test]
    fn a_sealed_node_has_its_existence_condition_at_its_path() {
        let text = "contract: {params: {n: {domain: rat}}, for_some: {b: {domain: int},
            h: {domain: int, ge: 1, witness: internal}, w: {domain: int, ge: 1, witness: internal},
            g: {domain: rat, gt: 0, witness: internal}, k: {domain: int, ge: 1, witness: internal}},
            rules: {fit: [$eq, n, [$add, [$mul, 3, h], [$mul, 5, w]]]}, accepts: {t: [b, [$mul, g, k]]}}
instances: {}";
        let d = with_latent(text, Level::L5);
        let Determination::Solvable(s) = &d else {
            panic!("solvable: {d:?}")
        };
        let existence: Vec<String> = s.cases[0]
            .system
            .seals
            .iter()
            .map(|s| {
                let r = s.existence.as_ref().unwrap();
                format!("{} {} {:?}", r.at, r.membership, r.bt)
            })
            .collect();
        assert_eq!(
            existence,
            [
                "accepts.t[1] {domain: rat, gt: 0} Call",
                "rules.fit.$eq[1] {domain: int, ge: 8, ne: [9, 10, 12, 15]} Parameter"
            ]
        );
    }
}
