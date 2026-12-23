//! Stage 3, determine: the reference determination, at L0 and L1.
//!
//! Determine decides, from structure alone, whether the contract is within the
//! profile, and which equation defines each variable (`spec/stages.md`,
//! determine; `spec/levels.md`, L0 and L1). At L0 a variable is bound only by a
//! direct read, in round 0, or by an equality rule with the variable alone on
//! one side and only bound values on the other, in the rounds after. L1 adds
//! rounds of inversion ([`crate::invert`]): when L0's rounds stall, one round
//! binds each variable still unbound that an equation defines, and L0's rounds
//! run again. Every equation that defines no variable is a check.
//!
//! A level cuts only the determination (`spec/levels.md`, What a level cuts):
//! every operator and relation, whatever its level, may appear wherever forward
//! evaluation reaches it from values already bound, and an equation that reads
//! one over bound values alone is a check. So `x: [h, w, (max h w)]` is solved
//! at L0, with `x₂` a check.
//!
//! When the rounds leave a variable unbound, the determination is beyond
//! profile when an equation that defines no variable reads an unbound one
//! through a term above the level: it needs that term's level. Otherwise, at
//! L0, which can't tell an undetermined contract from one that needs
//! inversion, it needs L1 (`spec/format.md`, The determination's outcome). At
//! L1 it is `undetermined` when the Dulmage–Mendelsohn decomposition of what is
//! left has an under-determined part, whose variables are `free`; and beyond
//! profile, needing L2, when it has none.
//!
//! An inversion is admitted on the assumption that its equation is one-to-one
//! in the unknown. Where that depends on parameter values, the reference
//! publishes it as a determinacy [`Condition`].

use std::fmt;

use crate::{
    eval::{
        Side,
        VarDef,
    },
    invert::try_define,
    path::Path,
    profile::{
        Extension,
        Level,
        Profile,
    },
    sexp::Rel,
    system::{
        DimRef,
        Equation,
        Requirement,
        RuleId,
        System,
        TermId,
        TermKind,
        VarId,
    },
};

/// The profile this implementation determines at: L1, with no extensions.
///
/// ```
/// use dimsolve::{
///     determine::implemented_profile,
///     profile::Level,
/// };
///
/// assert_eq!(implemented_profile().level(), Level::L1);
/// ```
pub fn implemented_profile() -> Profile {
    Profile::of_level(Level::L1)
}

/// The determination's outcome.
#[derive(Clone, Debug, PartialEq)]
pub enum Determination {
    /// The parameters and the accepted shapes determine every determined
    /// variable.
    Solvable(Reference),
    /// Some determined variables are never determined: `free`, sorted.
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

/// The reference determination of a solvable contract: which equation defines
/// each variable, in which round, and the equations left over, which are
/// checks.
#[derive(Clone, Debug, PartialEq)]
pub struct Reference {
    /// Each variable's definition, by variable.
    pub defs: Vec<VarDef>,
    /// The variables each round binds, in the order bound.
    pub rounds: Vec<Vec<VarId>>,
    /// The accepted dims that define no variable: `equality` checks, in path
    /// order.
    pub dim_checks: Vec<DimRef>,
    /// The rules that define no variable: checks, in path order.
    pub rule_checks: Vec<RuleId>,
}

/// A determinacy condition: a requirement over parameters that an inversion
/// needs to be one-to-one in its unknown, checked at instantiate.
#[derive(Clone, Debug, PartialEq)]
pub struct Condition {
    /// The variable whose defining equation needs it.
    pub unknown: VarId,
    /// The requirement: `rat_ne_0` on an operand, with no guards at L1.
    pub requirement: Requirement,
}

impl Reference {
    /// The determinacy conditions of the defining equations, in the order of
    /// `at`.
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
    ///     "contract: {params: {tile: {domain: int}}, for_some: {h: {domain: int}}, accepts: {a: [(* h tile)]}}\ninstances: {}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let Determination::Solvable(r) = determine(&sys, &implemented_profile()) else {
    ///     panic!()
    /// };
    /// let at: Vec<String> = r.conditions(&sys).iter().map(|c| c.requirement.at.to_string()).collect();
    /// assert_eq!(at, ["contract.accepts.a[0]/1"]);
    /// ```
    pub fn conditions(
        &self,
        sys: &System,
    ) -> Vec<Condition> {
        let mut out: Vec<Condition> = self
            .defs
            .iter()
            .filter_map(|d| match d {
                VarDef::Inverse(inv) => Some(inv),
                _ => None,
            })
            .flat_map(|inv| {
                inv.conditions(sys)
                    .into_iter()
                    .map(|requirement| Condition {
                        unknown: inv.unknown,
                        requirement,
                    })
            })
            .collect();
        out.sort_by(|a, b| a.requirement.at.cmp(&b.requirement.at));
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
///     "contract: {for_some: {b: {domain: int}, w: {domain: int}}, rules: {wide: (= w (* 2 b))}, accepts: {x: [b, b]}}",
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
    if let Some((needs, at)) = latent_profile(sys, profile) {
        return Ok(Determination::BeyondProfile {
            needs,
            at: Some(at),
        });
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

/// The profile a latent variable needs, when the profile lacks `latent`: the
/// first latent variable in path order, and the profile with `latent`, from L2.
fn latent_profile(
    sys: &System,
    profile: &Profile,
) -> Option<(Profile, Path)> {
    if profile.has(Extension::Latent) {
        return None;
    }
    let v = sys
        .vars
        .iter()
        .filter(|v| v.latent)
        .min_by(|a, b| a.at.cmp(&b.at))?;
    Some((
        Profile::new(profile.level().max(Level::L2), [Extension::Latent]),
        v.at.clone(),
    ))
}

/// The level that introduces a term's operator, when it applies one: `if` is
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
/// variable.
fn stuck_level(
    sys: &System,
    level: Level,
    relation: Option<Rel>,
    sides: &[TermId],
    unbound: &[bool],
) -> Option<Level> {
    let reads_unbound = |t: TermId| sys.vars_read(t).iter().any(|v| unbound[v.0]);
    let mut stuck = None;
    if let Some(rel) = relation
        && rel.level() > level
        && sides.iter().copied().any(reads_unbound)
    {
        stuck = Some(rel.level());
    }
    for t in sides.iter().flat_map(|side| sys.subterms(*side)) {
        if let Some(l) = term_level(&sys.term(t).kind)
            && l > level
            && reads_unbound(t)
        {
            stuck = stuck.max(Some(l));
        }
    }
    stuck
}

/// The reference determination's rounds at a level (`spec/levels.md`, L0 and
/// L1).
///
/// Round 0 reads each variable from the first accepted dim, in path order,
/// that is the variable alone. Then L0's rounds run until one binds nothing:
/// each binds each variable still unbound that an equality rule can bind from
/// the variables bound in earlier rounds, from the first such rule in path
/// order. From L1, one round of inversion then binds each variable still
/// unbound that some equation defines from the variables bound in earlier
/// rounds, from the first such equation in path order; and L0's rounds run
/// again, and so on, until a round of inversion binds nothing.
fn rounds(
    sys: &System,
    level: Level,
) -> Determination {
    let n = sys.vars.len();
    let mut defs: Vec<Option<VarDef>> = vec![None; n];
    let mut round_of: Vec<Option<usize>> = vec![None; n];
    let mut rounds: Vec<Vec<VarId>> = Vec::new();
    let equations = sys.equations();
    let mut used = vec![false; equations.len()];

    // Round 0: direct reads, in path order.
    let mut round0 = Vec::new();
    for (i, eq) in equations.iter().enumerate() {
        let Equation::Dim(d) = *eq else {
            continue;
        };
        if let Some(v) = sys.lone_var(sys.accepts[d.shape.0].dims[d.index].term)
            && defs[v.0].is_none()
        {
            defs[v.0] = Some(VarDef::Dim(d));
            round_of[v.0] = Some(0);
            used[i] = true;
            round0.push(v);
        }
    }
    rounds.push(round0);

    loop {
        // L0's rounds: equality rules with a variable alone on one side.
        loop {
            let k = rounds.len();
            let mut this_round = Vec::new();
            for (i, eq) in equations.iter().enumerate() {
                let Equation::Rule(r) = *eq else {
                    continue;
                };
                if used[i] {
                    continue;
                }
                let rel = &sys.rules[r.0].relation;
                for (alone, side, other) in
                    [(Side::Lhs, rel.lhs, rel.rhs), (Side::Rhs, rel.rhs, rel.lhs)]
                {
                    let Some(v) = sys.lone_var(side) else {
                        continue;
                    };
                    let earlier = |x: VarId| round_of[x.0].is_some_and(|rd| rd < k);
                    if defs[v.0].is_none() && sys.vars_read(other).into_iter().all(earlier) {
                        defs[v.0] = Some(VarDef::Rule { rule: r, alone });
                        round_of[v.0] = Some(k);
                        used[i] = true;
                        this_round.push(v);
                        break;
                    }
                }
            }
            if this_round.is_empty() {
                break;
            }
            rounds.push(this_round);
        }
        if level < Level::L1 {
            break;
        }
        // One round of inversion.
        let k = rounds.len();
        let mut this_round = Vec::new();
        for (i, eq) in equations.iter().enumerate() {
            if used[i] {
                continue;
            }
            let earlier = |x: VarId| round_of[x.0].is_some_and(|rd| rd < k);
            let unbound: Vec<VarId> = sys
                .equation_vars(*eq)
                .into_iter()
                .filter(|v| !earlier(*v))
                .collect();
            let [v] = unbound[..] else {
                continue;
            };
            if defs[v.0].is_some() {
                continue;
            }
            if let Some(inv) = try_define(sys, *eq, v, earlier) {
                defs[v.0] = Some(VarDef::Inverse(inv));
                round_of[v.0] = Some(k);
                used[i] = true;
                this_round.push(v);
            }
        }
        if this_round.is_empty() {
            break;
        }
        rounds.push(this_round);
    }

    let dim_checks: Vec<DimRef> = equations
        .iter()
        .zip(&used)
        .filter_map(|(eq, u)| match eq {
            Equation::Dim(d) if !u => Some(*d),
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

    let unbound: Vec<bool> = sys
        .vars
        .iter()
        .zip(&defs)
        .map(|(v, d)| d.is_none() && !v.latent)
        .collect();
    let first_unbound = sys
        .vars
        .iter()
        .zip(&unbound)
        .filter(|(_, u)| **u)
        .map(|(v, _)| &v.at)
        .min();
    if let Some(at) = first_unbound {
        if let Some((needs, at)) = stuck_above(sys, level, &unbound, &dim_checks, &rule_checks) {
            return Determination::BeyondProfile {
                needs: Profile::of_level(needs),
                at: Some(at),
            };
        }
        // An L0 implementation can't tell an undetermined contract from one
        // that needs inversion.
        let next = match level {
            Level::L0 => Level::L1,
            _ => {
                let left: Vec<Equation> = equations
                    .iter()
                    .zip(&used)
                    .filter(|(_, u)| !**u)
                    .map(|(eq, _)| *eq)
                    .collect();
                let free = under_determined(sys, &unbound, &left);
                if !free.is_empty() {
                    let mut free: Vec<String> =
                        free.iter().map(|v| sys.vars[v.0].name.clone()).collect();
                    free.sort();
                    return Determination::Undetermined { free };
                }
                Level::L2
            }
        };
        return Determination::BeyondProfile {
            needs: Profile::of_level(next),
            at: Some(at.clone()),
        };
    }
    Determination::Solvable(Reference {
        defs: defs
            .into_iter()
            .map(|d| d.expect("every variable is bound"))
            .collect(),
        rounds,
        dim_checks,
        rule_checks,
    })
}

/// The variables of the under-determined part of the Dulmage–Mendelsohn
/// decomposition of the equations that define none and the variables left
/// unbound, with an edge wherever an equation reads a variable
/// (`spec/levels.md`, L1): every variable reached by an alternating path from
/// a variable that a maximum matching leaves unmatched. The part does not
/// depend on which maximum matching is taken. In variable order.
fn under_determined(
    sys: &System,
    unbound: &[bool],
    equations: &[Equation],
) -> Vec<VarId> {
    let reads: Vec<Vec<VarId>> = equations
        .iter()
        .map(|eq| {
            sys.equation_vars(*eq)
                .into_iter()
                .filter(|v| unbound[v.0])
                .collect()
        })
        .collect();
    // A maximum matching, by augmenting paths from each equation in turn.
    let mut var_match: Vec<Option<usize>> = vec![None; unbound.len()];
    fn augment(
        e: usize,
        reads: &[Vec<VarId>],
        seen: &mut [bool],
        var_match: &mut [Option<usize>],
    ) -> bool {
        for v in &reads[e] {
            if seen[v.0] {
                continue;
            }
            seen[v.0] = true;
            if var_match[v.0].is_none_or(|f| augment(f, reads, seen, var_match)) {
                var_match[v.0] = Some(e);
                return true;
            }
        }
        false
    }
    for e in 0..equations.len() {
        let mut seen = vec![false; unbound.len()];
        augment(e, &reads, &mut seen, &mut var_match);
    }
    let mut eq_match: Vec<Option<VarId>> = vec![None; equations.len()];
    for (v, e) in var_match.iter().enumerate() {
        if let Some(e) = e {
            eq_match[*e] = Some(VarId(v));
        }
    }
    // Alternating paths from the unmatched variables: a variable to each
    // equation that reads it, and an equation to its matched variable.
    let mut reached = vec![false; unbound.len()];
    let mut queue: Vec<VarId> = (0..unbound.len())
        .filter(|v| unbound[*v] && var_match[*v].is_none())
        .map(VarId)
        .collect();
    for v in &queue {
        reached[v.0] = true;
    }
    while let Some(v) = queue.pop() {
        for (e, vs) in reads.iter().enumerate() {
            if !vs.contains(&v) {
                continue;
            }
            if let Some(w) = eq_match[e]
                && !reached[w.0]
            {
                reached[w.0] = true;
                queue.push(w);
            }
        }
    }
    (0..unbound.len())
        .filter(|v| reached[*v])
        .map(VarId)
        .collect()
}

/// The first equation in path order, of the accepted dims and the equality
/// rules that define no variable, on which the rounds are stuck above `level`;
/// with the level it needs, and its path. A comparison rule is not an
/// equation: no level solves from it, so it is never stuck.
fn stuck_above(
    sys: &System,
    level: Level,
    unbound: &[bool],
    dim_checks: &[DimRef],
    rule_checks: &[RuleId],
) -> Option<(Level, Path)> {
    let dims = dim_checks.iter().map(|d| {
        let dim = &sys.accepts[d.shape.0].dims[d.index];
        (&dim.at, stuck_level(sys, level, None, &[dim.term], unbound))
    });
    let rules = rule_checks
        .iter()
        .filter(|r| sys.rules[r.0].relation.rel == Rel::Eq)
        .map(|r| {
            let rel = &sys.rules[r.0].relation;
            (
                &rel.at,
                stuck_level(sys, level, Some(rel.rel), &[rel.lhs, rel.rhs], unbound),
            )
        });
    dims.chain(rules)
        .filter_map(|(at, stuck)| Some((stuck?, at.clone())))
        .min_by(|a, b| a.1.cmp(&b.1))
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
                .map(|round| round.iter().map(|v| sys.vars[v.0].name.clone()).collect())
                .collect(),
            other => panic!("{other:?}"),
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
  let: {twice_n: (* 2 n)}
  rules: {wide: (= twice_n w), half: (= (+ b c) n), same: (= w (* 2 (+ b c)))}
  accepts: {x: [b, c, (+ b c)]}
";
        // `same` binds w in round 1, from b and c: it comes before `wide` in
        // path order, and `wide` reads n, which round 1 binds.
        assert_eq!(rounds(text), [vec!["b", "c"], vec!["n", "w"]]);
        let text = "
contract:
  for_some: {b: {domain: int}, n: {domain: int}, w: {domain: int}}
  let: {twice_n: (* 2 n)}
  rules: {wide: (= twice_n w), half: (= b n)}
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
            r.defs[0],
            VarDef::Dim(DimRef {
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
            "contract: {for_some: {b: {domain: int}, h: {domain: int}, d: {domain: int}}, accepts: {a: [b, (* h 2), (+ d 1)]}}",
        );
        assert_eq!(
            unbound,
            Determination::BeyondProfile {
                needs: Profile::of_level(Level::L1),
                at: Some(Path::root().key("contract").key("for_some").key("d")),
            }
        );
        let latent = determination(
            "contract: {for_some: {b: {domain: int}, g: {domain: int, latent: true}}, accepts: {a: [b]}}",
        );
        assert!(matches!(
            latent,
            Determination::BeyondProfile { needs, .. } if needs.has(Extension::Latent)
        ));
    }

    #[test]
    fn operators_above_l0_over_bound_values_are_checks() {
        // `max`, `div`, `^` and `if` read only h and w, which round 0 binds:
        // each dim that applies one is a check, as is the comparison rule.
        let text = "
contract:
  for_some: {h: {domain: int}, w: {domain: int}}
  rules: {tall: (>= h w), even: (= 0 (mod w 2))}
  accepts: {x: [h, w, (max h w), (div h 4), (^ w 2), (if (> h 4) (- h 4) 1)]}
  yields: {y: [(abs (- h w)), (ceil (/ h 3))]}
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
  rules: {wide: (= w (max h 2))}
  accepts: {x: [h]}
";
        assert_eq!(rounds(text), [vec!["h"], vec!["w"]]);
    }

    #[test]
    fn stuck_above_l0_needs_the_level_of_the_term() {
        // h is read only through `max`: the rounds are stuck on it.
        let stuck = "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {x: [w, (max h w)]}}";
        assert_eq!(
            beyond(stuck),
            (Level::L4, "contract.accepts.x[1]".to_string())
        );
        // Through `^`, inside a sym.
        let pow = "contract: {for_some: {h: {domain: int}}, let: {sq: (^ h 2)}, accepts: {x: [(+ sq 1)]}}";
        assert_eq!(
            beyond(pow),
            (Level::L5, "contract.accepts.x[0]".to_string())
        );
        // A comparison rule, the only rule that reads h, is a check, never
        // an equation: nothing is stuck, and h needs L1.
        let rel = "contract: {for_some: {h: {domain: int}, w: {domain: int}}, rules: {r: (< h w)}, accepts: {x: [w]}}";
        assert_eq!(beyond(rel), (Level::L1, "contract.for_some.h".to_string()));
        // The first stuck equation in path order: L4 splits the `abs`, which
        // binds w.
        let first =
            "contract: {for_some: {w: {domain: int}}, accepts: {x: [(abs (- w 4)), (^ w 2)]}}";
        assert_eq!(
            beyond(first),
            (Level::L4, "contract.accepts.x[0]".to_string())
        );
        // A term above L0 over bound values alone doesn't make it stuck: h
        // needs an inversion of `*`.
        let inversion = "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {x: [w, (max w 2), (* 2 h)]}}";
        assert_eq!(
            beyond(inversion),
            (Level::L1, "contract.for_some.h".to_string())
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
        let text = "contract: {for_some: {b: {domain: int}, x: {domain: int}}, rules: {twice: (= x (* 2 b))}, accepts: {a: [b, (+ x b)]}}";
        assert_eq!(rounds_at(text, &l1()), [vec!["b"], vec!["x"]]);
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        let Determination::Solvable(r) = determine(&sys, &l1()) else {
            panic!()
        };
        assert_eq!(r.dim_checks.len(), 1);
        assert_eq!(r.dim_checks[0].index, 1);
        assert!(matches!(r.defs[1], VarDef::Rule { .. }));
    }

    #[test]
    fn rounds_alternate_and_bind_from_earlier_rounds() {
        // inversion.yaml: b by a[0]; n by after, an L0 round; h and d by
        // inversion; s by inversion once d is bound, a round later.
        let text = "
contract:
  params: {tile: {domain: int}, pad: {domain: int, ge: 0}}
  for_some: {b: {domain: int, ge: 1}, h: {domain: int, ge: 1}, d: {domain: int, ge: 0}, n: {domain: int}, s: {domain: rat}}
  rules: {after: (= n (+ b 1))}
  accepts: {a: [b, (+ (* h tile) (* 2 pad)), (+ d 1)], x: [(- n 1)], p: [(* s d)]}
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
        let text = "contract: {for_some: {h: {domain: rat}, n: {domain: rat}}, rules: {after: (= n (+ h 1))}, accepts: {a: [(* h 2)]}}";
        assert_eq!(rounds_at(text, &l1()), [vec![], vec!["h"], vec!["n"]]);
    }

    #[test]
    fn the_first_defining_equation_in_path_order_defines() {
        let text = "contract: {for_some: {h: {domain: rat}}, rules: {r: (= 4 (* 2 h))}, accepts: {b: [(+ h 1)], a: [(- h 1)]}}";
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        let Determination::Solvable(r) = determine(&sys, &l1()) else {
            panic!()
        };
        assert_eq!(
            sys.equation_at(r.defs[0].equation()).to_string(),
            "contract.accepts.a[0]"
        );
        assert_eq!(r.dim_checks.len(), 1);
        assert_eq!(r.rule_checks.len(), 1);
    }

    #[test]
    fn undetermined_names_the_under_determined_part() {
        // h and w occur only in their sum; z is defined from h by a rule.
        let text = "contract: {for_some: {b: {domain: int}, h: {domain: int}, w: {domain: int}, z: {domain: int}}, rules: {same: (= z h)}, accepts: {a: [b, (+ h w)]}}";
        assert_eq!(
            at_l1(text),
            Determination::Undetermined {
                free: vec!["h".into(), "w".into(), "z".into()]
            }
        );
        // A variable read by no equation at all.
        let text = "contract: {for_some: {b: {domain: int}, g: {domain: int}}, accepts: {a: [b]}}";
        assert_eq!(
            at_l1(text),
            Determination::Undetermined {
                free: vec!["g".into()]
            }
        );
        // With an under-determined part and a block, it is undetermined, with
        // the part's variables alone.
        let text = "contract: {for_some: {h: {domain: int}, w: {domain: int}, u: {domain: int}, v: {domain: int}, z: {domain: int}}, accepts: {a: [(+ h w), (- h w), (+ u v z)]}}";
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
                "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [(+ h w), (- h w)]}}"
            ),
            Level::L2
        );
        // An unknown that occurs twice in its equation.
        assert_eq!(
            needs("contract: {for_some: {h: {domain: int}}, accepts: {a: [(+ h h 1)]}}"),
            Level::L2
        );
        // A quotient that must be 0: the rule never defines q.
        assert_eq!(
            needs(
                "contract: {for_some: {q: {domain: rat}}, rules: {r: (= (/ 6 q) 0)}, yields: {y: [1]}}"
            ),
            Level::L2
        );
        // Stuck on a term above L1, before the under-determined part.
        assert_eq!(
            needs(
                "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {x: [(max h w)]}}"
            ),
            Level::L4
        );
    }

    #[test]
    fn a_contract_l0_solves_gets_the_same_determination_at_l1() {
        let text = "
contract:
  for_some: {b: {domain: int}, c: {domain: int}, n: {domain: int}, w: {domain: int}}
  let: {twice_n: (* 2 n)}
  rules: {wide: (= twice_n w), half: (= (+ b c) n), same: (= w (* 2 (+ b c)))}
  accepts: {x: [b, c, (+ b c)]}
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
        defs: &[Option<VarDef>],
    ) -> Vec<(VarId, Equation)> {
        let used: Vec<Equation> = defs.iter().flatten().map(VarDef::equation).collect();
        let earlier = |v: VarId| defs[v.0].is_some();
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
            let unbound: Vec<VarId> = sys
                .equation_vars(eq)
                .into_iter()
                .filter(|v| !earlier(*v))
                .collect();
            if let [v] = unbound[..]
                && !out.iter().any(|(w, _)| *w == v)
                && try_define(sys, eq, v, earlier).is_some()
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
            let mut defs: Vec<Option<VarDef>> = vec![None; sys.vars.len()];
            for d in r.rounds[0].iter() {
                prop_assert!(matches!(r.defs[d.0], VarDef::Dim(_)));
                defs[d.0] = Some(r.defs[d.0].clone());
            }
            for round in &r.rounds[1..] {
                let expected = next_round(&sys, &defs);
                let got: Vec<(VarId, Equation)> =
                    round.iter().map(|v| (*v, r.defs[v.0].equation())).collect();
                prop_assert_eq!(&got, &expected, "{}", text);
                for v in round {
                    prop_assert!(r.defs[v.0].reads(&sys).iter().all(|w| defs[w.0].is_some()));
                }
                for v in round {
                    defs[v.0] = Some(r.defs[v.0].clone());
                }
            }
            prop_assert!(next_round(&sys, &defs).is_empty());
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

    #[test]
    fn higher_profiles_are_unsupported() {
        let sys = resolve_case(&read_case("contract: {for_some: {}, yields: {y: [1]}}").unwrap())
            .unwrap()
            .system;
        assert!(try_determine(&sys, &Profile::of_level(Level::L2)).is_err());
        assert!(try_determine(&sys, &Profile::of_level(Level::L1)).is_ok());
    }
}
