//! Stage 3, determine: the reference determination, at L0.
//!
//! Determine decides, from structure alone, whether the contract is within the
//! profile, and which equation defines each variable (`spec/stages.md`,
//! determine; `spec/levels.md`, L0). At L0 a variable is bound only by a direct
//! read, in round 0, or by an equality rule with the variable alone on one side
//! and only bound values on the other, in the rounds after. Every other
//! equation is a check.
//!
//! An L0 implementation can't tell an undetermined contract from one that needs
//! inversion, so a variable the rounds leave unbound makes the determination
//! beyond profile, needing L1 (`spec/format.md`, The determination's outcome).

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
    if let Some((needs, at)) = syntactic_profile(sys, profile) {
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

/// The syntactic part of the profile check (resolve's, `spec/stages.md`): the
/// first operator or relation above the profile's level in path order, then a
/// latent variable, which needs `latent`.
fn syntactic_profile(
    sys: &System,
    profile: &Profile,
) -> Option<(Profile, Path)> {
    let mut above: Vec<(Path, Level)> = Vec::new();
    for t in &sys.terms {
        match &t.kind {
            TermKind::Op(op, _) if op.level() > profile.level() => {
                above.push((t.at.clone(), op.level()))
            }
            TermKind::If(r, _, _) => {
                above.push((t.at.clone(), Level::L4));
                if r.rel.level() > profile.level() {
                    above.push((r.at.clone(), r.rel.level()));
                }
            }
            _ => {}
        }
    }
    let relations = sys
        .rules
        .iter()
        .map(|r| &r.relation)
        .chain(sys.requires.iter().flat_map(|d| d.when.iter()));
    for r in relations {
        if r.rel.level() > profile.level() {
            above.push((r.at.clone(), r.rel.level()));
        }
    }
    if let Some((at, _)) = above.iter().min_by(|a, b| a.0.cmp(&b.0)) {
        let level = above.iter().map(|(_, l)| *l).max().unwrap_or(Level::L0);
        return Some((Profile::of_level(level), at.clone()));
    }
    if !profile.has(Extension::Latent)
        && let Some(v) = sys
            .vars
            .iter()
            .filter(|v| v.latent)
            .min_by(|a, b| a.at.cmp(&b.at))
    {
        return Some((
            Profile::new(profile.level().max(Level::L2), [Extension::Latent]),
            v.at.clone(),
        ));
    }
    None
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

    let unbound = sys
        .vars
        .iter()
        .enumerate()
        .filter(|(i, v)| defs[*i].is_none() && !v.latent)
        .map(|(_, v)| &v.at)
        .min();
    if let Some(at) = unbound {
        return Determination::BeyondProfile {
            needs: Profile::of_level(Level::L1),
            at: Some(at.clone()),
        };
    }
    let rule_checks = rules.into_iter().filter(|r| !used[r.0]).collect();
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
        let piecewise =
            determination("contract: {for_some: {b: {domain: int}}, accepts: {a: [b, (max b 1)]}}");
        assert!(matches!(
            piecewise,
            Determination::BeyondProfile { needs, .. } if needs == Profile::of_level(Level::L4)
        ));
        let comparison = determination(
            "contract: {for_some: {b: {domain: int}}, rules: {r: (< b 3)}, accepts: {a: [b]}}",
        );
        assert!(matches!(comparison, Determination::BeyondProfile { .. }));
        let latent = determination(
            "contract: {for_some: {b: {domain: int}, g: {domain: int, latent: true}}, accepts: {a: [b]}}",
        );
        assert!(matches!(
            latent,
            Determination::BeyondProfile { needs, .. } if needs.has(Extension::Latent)
        ));
    }

    #[test]
    fn higher_profiles_are_unsupported() {
        let sys = resolve_case(&read_case("contract: {for_some: {}, yields: {y: [1]}}").unwrap())
            .unwrap()
            .system;
        assert!(try_determine(&sys, &Profile::of_level(Level::L1)).is_err());
    }
}
