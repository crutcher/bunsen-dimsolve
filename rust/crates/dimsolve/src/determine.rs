//! Stage 3, determine: the reference determination, at L0.
//!
//! Determine decides, from structure alone, whether the contract is within the
//! profile, and which equation defines each variable (`spec/stages.md`,
//! determine; `spec/levels.md`, L0). At L0 a variable is bound only by a direct
//! read, in round 0, or by an equality rule with the variable alone on one side
//! and only bound values on the other, in the rounds after. Every other
//! equation is a check.
//!
//! A level cuts only the determination (`spec/levels.md`, What a level cuts):
//! every operator and relation, whatever its level, may appear wherever forward
//! evaluation reaches it from values already bound, and an equation that reads
//! one over bound values alone is a check. So `x: [h, w, (max h w)]` is solved
//! at L0, with `x₂` a check.
//!
//! An L0 implementation can't tell an undetermined contract from one that needs
//! inversion, so a variable the rounds leave unbound makes the determination
//! beyond profile (`spec/format.md`, The determination's outcome). It needs the
//! level of a term the rounds are stuck on, when an equation that defines no
//! variable reads an unbound one through a term above L0, and L1 otherwise.

use std::fmt;

use crate::{
    eval::{
        Side,
        VarDef,
    },
    path::Path,
    profile::{
        Extension,
        Level,
        Profile,
    },
    sexp::Rel,
    system::{
        DimRef,
        RuleId,
        ShapeId,
        System,
        TermId,
        TermKind,
        VarId,
    },
};

/// The profile this implementation determines at: L0, with no extensions.
pub fn implemented_profile() -> Profile {
    Profile::of_level(Level::L0)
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
    Ok(l0_rounds(sys))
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

/// L0's rounds: round 0 reads variables from accepted dims that are the
/// variable alone; each later round binds each variable still unbound that an
/// equality rule can bind from the variables bound in earlier rounds, from
/// the first such rule in path order.
fn l0_rounds(sys: &System) -> Determination {
    let mut defs: Vec<Option<VarDef>> = vec![None; sys.vars.len()];
    let mut round_of: Vec<Option<usize>> = vec![None; sys.vars.len()];
    let mut rounds: Vec<Vec<VarId>> = Vec::new();

    // Round 0: direct reads, in path order.
    let mut dims: Vec<DimRef> = sys
        .accepts
        .iter()
        .enumerate()
        .flat_map(|(s, shape)| {
            (0..shape.dims.len()).map(move |index| DimRef {
                shape: ShapeId(s),
                index,
            })
        })
        .collect();
    dims.sort_by(|a, b| dim_at(sys, *a).cmp(dim_at(sys, *b)));
    let mut round0 = Vec::new();
    let mut dim_checks = Vec::new();
    for d in &dims {
        let term = sys.accepts[d.shape.0].dims[d.index].term;
        match sys.lone_var(term) {
            Some(v) if defs[v.0].is_none() => {
                defs[v.0] = Some(VarDef::Dim(*d));
                round_of[v.0] = Some(0);
                round0.push(v);
            }
            _ => dim_checks.push(*d),
        }
    }
    rounds.push(round0);

    // The later rounds: equality rules, in path order.
    let mut rules: Vec<RuleId> = (0..sys.rules.len()).map(RuleId).collect();
    rules.sort_by(|a, b| sys.rules[a.0].relation.at.cmp(&sys.rules[b.0].relation.at));
    let mut used = vec![false; sys.rules.len()];
    loop {
        let k = rounds.len();
        let mut this_round = Vec::new();
        for r in &rules {
            let rel = &sys.rules[r.0].relation;
            if used[r.0] || rel.rel != Rel::Eq {
                continue;
            }
            for (alone, side, other) in
                [(Side::Lhs, rel.lhs, rel.rhs), (Side::Rhs, rel.rhs, rel.lhs)]
            {
                let Some(v) = sys.lone_var(side) else {
                    continue;
                };
                let earlier = |x: VarId| round_of[x.0].is_some_and(|rd| rd < k);
                if defs[v.0].is_none() && sys.vars_read(other).into_iter().all(earlier) {
                    defs[v.0] = Some(VarDef::Rule { rule: *r, alone });
                    round_of[v.0] = Some(k);
                    used[r.0] = true;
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

    let rule_checks: Vec<RuleId> = rules.into_iter().filter(|r| !used[r.0]).collect();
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
        return stuck_above(sys, Level::L0, &unbound, &dim_checks, &rule_checks).map_or_else(
            || Determination::BeyondProfile {
                needs: Profile::of_level(Level::L1),
                at: Some(at.clone()),
            },
            |(needs, at)| Determination::BeyondProfile {
                needs: Profile::of_level(needs),
                at: Some(at),
            },
        );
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

fn dim_at(
    sys: &System,
    d: DimRef,
) -> &Path {
    &sys.accepts[d.shape.0].dims[d.index].at
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        read::read_case,
        resolve::resolve_case,
    };

    fn determination(text: &str) -> Determination {
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        determine(&sys, &implemented_profile())
    }

    fn rounds(text: &str) -> Vec<Vec<String>> {
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        match determine(&sys, &implemented_profile()) {
            Determination::Solvable(r) => r
                .rounds
                .iter()
                .map(|round| round.iter().map(|v| sys.vars[v.0].name.clone()).collect())
                .collect(),
            other => panic!("{other:?}"),
        }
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
        let Determination::Solvable(r) = determine(&sys, &implemented_profile()) else {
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
        let Determination::Solvable(r) = determine(&sys, &implemented_profile()) else {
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

    #[test]
    fn higher_profiles_are_unsupported() {
        let sys = resolve_case(&read_case("contract: {for_some: {}, yields: {y: [1]}}").unwrap())
            .unwrap()
            .system;
        assert!(try_determine(&sys, &Profile::of_level(Level::L1)).is_err());
    }
}
