//! The signature, the complete template, and prune's marks.
//!
//! The **complete template** (`spec/stages.md`) is what the contract requires,
//! written out in full: the implied rules, checked at instantiate; the
//! determinacy conditions, when the determination is solvable (none at L0),
//! checked at instantiate too: the requirements of the reference's inversions,
//! and its block conditions, each case's with the guards of the splits before
//! it as its `when`, once for each `when`; and the call requirements, checked
//! at invoke.
//! With `latent`, each sealed node's existence condition joins the implied
//! rules or the call requirements, by its binding time.
//! [`prune`] marks the items the cover rule leaves out: what is left is the
//! pruned template. It leaves out no block condition. The marks never change
//! which checks run, or what they report.

use std::collections::BTreeSet;

use crate::{
    affine::Block,
    determine::{
        CaseGuard,
        Determination,
    },
    expr::Expr,
    membership::Membership,
    path::Path,
    system::{
        Guard,
        Requirement,
        System,
        Unknown,
    },
};

/// The parameter domain as written: what a caller sees before instantiating.
#[derive(Clone, Debug, PartialEq)]
pub struct Signature {
    /// Each parameter's membership, expanded, in written order.
    pub params: Vec<(String, Membership)>,
    /// The names of the written rules over parameters alone that read a
    /// parameter, sorted. A rule over constants alone is resolve's.
    pub rules: Vec<String>,
    /// The names of the declared requirements over parameters alone that read
    /// a parameter, sorted.
    pub requires: Vec<String>,
}

impl Signature {
    /// The signature of a system.
    pub fn of(sys: &System) -> Signature {
        let mut rules: Vec<String> = sys
            .rules
            .iter()
            .filter(|r| r.bt.is_parameter_time())
            .map(|r| r.name.clone())
            .collect();
        rules.sort();
        let mut requires: Vec<String> = sys
            .requires
            .iter()
            .filter(|d| d.bt.is_parameter_time())
            .map(|d| d.name.clone())
            .collect();
        requires.sort();
        Signature {
            params: sys
                .params
                .iter()
                .map(|p| (p.name.clone(), p.membership.clone()))
                .collect(),
            rules,
            requires,
        }
    }
}

/// An item of the complete template, as a result publishes it.
#[derive(Clone, Debug, PartialEq)]
pub struct Item {
    /// Its path.
    pub at: Path,
    /// The membership its operand must be in.
    pub membership: Membership,
    /// Its guards, each a relation, outermost first.
    pub when: Vec<Expr>,
    /// Whether the cover rule leaves it out.
    pub pruned: bool,
}

/// A block condition, as a result publishes it (`spec/format.md`, The
/// document): a block whose coefficients are known at instantiate, and which
/// must be nonsingular there.
#[derive(Clone, Debug, PartialEq)]
pub struct BlockItem {
    /// The paths of its equations, in path order.
    pub block: Vec<Path>,
    /// The variables it binds, by name, sorted: no quotient or remainder.
    pub variables: Vec<String>,
    /// Its case's guards, of the splits before it, each a relation, in split
    /// order (`spec/levels.md`, L4).
    pub when: Vec<Expr>,
}

impl BlockItem {
    /// A block's item, with no guards.
    pub fn of(
        sys: &System,
        block: &Block,
    ) -> BlockItem {
        let mut variables: Vec<String> = block
            .unknowns
            .iter()
            .filter_map(|u| match u {
                Unknown::Var(v) => Some(sys.vars[v.0].name.clone()),
                Unknown::Part(..) => None,
            })
            .collect();
        variables.sort();
        BlockItem {
            block: block.paths(sys),
            variables,
            when: vec![],
        }
    }
}

/// A determinacy condition: a requirement, or a block condition.
#[derive(Clone, Debug, PartialEq)]
pub enum Determinacy {
    /// A requirement of an inversion.
    Requirement(Box<Item>),
    /// A block condition.
    Block(BlockItem),
}

impl Determinacy {
    /// The path it is ordered by: a requirement's, or a block's first
    /// equation's.
    pub fn at(&self) -> &Path {
        match self {
            Determinacy::Requirement(i) => &i.at,
            Determinacy::Block(b) => &b.block[0],
        }
    }
}

/// The complete template, with prune's marks.
#[derive(Clone, Debug, PartialEq)]
pub struct CompleteTemplate {
    /// The implied rules, in path order.
    pub implied: Vec<Item>,
    /// The determinacy conditions, in path order, a block by its first
    /// equation's; `None` when the determination is not solvable.
    pub determinacy: Option<Vec<Determinacy>>,
    /// The call requirements, in path order.
    pub call: Vec<Item>,
}

impl CompleteTemplate {
    /// The complete template of a system under its determination, with prune's
    /// marks.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     determine::{
    ///         determine,
    ///         implemented_profile,
    ///     },
    ///     read::read_case,
    ///     resolve::resolve_case,
    ///     template::CompleteTemplate,
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {for_some: {b: {domain: int, ge: 1}, c: {domain: int}}, accepts: {x: [b, c]}, yields: {y: [b, c]}}",
    /// )
    /// .unwrap();
    /// let sys = resolve_case(&case).unwrap().system;
    /// let t = CompleteTemplate::of(&sys, &determine(&sys, &implemented_profile()));
    /// let marks: Vec<(String, bool)> = t.call.iter().map(|i| (i.at.to_string(), i.pruned)).collect();
    /// assert_eq!(
    ///     marks,
    ///     [
    ///         ("yields.y[0]".to_string(), true),
    ///         ("yields.y[1]".to_string(), false)
    ///     ]
    /// );
    /// ```
    pub fn of(
        sys: &System,
        determination: &Determination,
    ) -> CompleteTemplate {
        let Determination::Solvable(solved) = determination else {
            return prune(sys, &sys.implied, None, &sys.call);
        };
        // Each case's, with the guards of the splits before it, once for each
        // `when`: one requirement on an operand, though two inversions may
        // step past it through a sym they share, or two cases share it.
        let written = |guards: &[CaseGuard]| -> Vec<Guard> {
            guards.iter().map(|g| g.written.clone()).collect()
        };
        let mut seen: BTreeSet<(Path, Vec<String>)> = BTreeSet::new();
        let mut list: Vec<Requirement> = Vec::new();
        let mut blocks: Vec<BlockItem> = Vec::new();
        for case in &solved.cases {
            for c in case.reference.conditions(&case.system) {
                let guards = written(case.when_of(c.unknown));
                let key = (
                    c.requirement.at.clone(),
                    guards.iter().map(|g| sys.print_guard(g)).collect(),
                );
                if seen.insert(key) {
                    list.push(Requirement {
                        guards,
                        ..c.requirement
                    });
                }
            }
            for b in case.reference.block_conditions(&case.system) {
                let when: Vec<Expr> = case
                    .when_of(b.unknowns[0])
                    .iter()
                    .map(|g| sys.guard_expr(&g.written))
                    .collect();
                let item = BlockItem {
                    when,
                    ..BlockItem::of(&case.system, b)
                };
                if !blocks.contains(&item) {
                    blocks.push(item);
                }
            }
        }
        list.sort_by(|a, b| a.at.cmp(&b.at));
        // The existence conditions of the sealed nodes (`latent`), each once,
        // with the rules of their binding time, after those at the same path.
        // A sealed node is written as its case's system writes it.
        let mut implied: Vec<Candidate> = candidates(sys, &sys.implied);
        let mut call: Vec<Candidate> = candidates(sys, &sys.call);
        let mut existence: Vec<&Requirement> = Vec::new();
        for case in &solved.cases {
            for seal in &case.system.seals {
                let r = seal
                    .existence
                    .as_ref()
                    .expect("a sealed node's existence is decided");
                if !existence.contains(&r) {
                    existence.push(r);
                    let to = if r.bt.is_parameter_time() {
                        &mut implied
                    } else {
                        &mut call
                    };
                    to.push(Candidate::of(&case.system, r));
                }
            }
        }
        implied.sort_by(|a, b| a.at.cmp(&b.at));
        call.sort_by(|a, b| a.at.cmp(&b.at));
        let mut t = marked(sys, implied, Some(candidates(sys, &list)), call);
        if let Some(d) = &mut t.determinacy {
            d.extend(blocks.into_iter().map(Determinacy::Block));
            d.sort_by(|a, b| a.at().cmp(b.at()));
        }
        t
    }
}

/// A candidate for the cover rule: an operand and its guards, as written, and
/// its membership. Expressions compare as their written forms do.
struct Cover {
    operand: Expr,
    guards: Vec<Expr>,
    membership: Membership,
}

impl Cover {
    /// Whether A (self) covers B: the same operand, A's guards among B's, and
    /// A's membership within B's.
    fn covers(
        &self,
        b: &Cover,
    ) -> bool {
        self.operand == b.operand
            && self.guards.iter().all(|g| b.guards.contains(g))
            && self.membership.lies_within(&b.membership)
    }
}

/// A requirement of the complete template, written: its path, and what the
/// cover rule compares.
struct Candidate {
    at: Path,
    cover: Cover,
}

impl Candidate {
    /// A requirement, written as `sys` writes its operand and guards.
    fn of(
        sys: &System,
        r: &Requirement,
    ) -> Candidate {
        Candidate {
            at: r.at.clone(),
            cover: Cover {
                operand: sys.operand_expr(r.operand),
                guards: r.guards.iter().map(|g| sys.guard_expr(g)).collect(),
                membership: r.membership.clone(),
            },
        }
    }
}

fn candidates(
    sys: &System,
    list: &[Requirement],
) -> Vec<Candidate> {
    list.iter().map(|r| Candidate::of(sys, r)).collect()
}

/// The cover rule (`spec/stages.md`, prune): each parameter's and variable's
/// membership, on its name, and each declared requirement, cover; then the
/// implied rules, the determinacy conditions and the call requirements are
/// taken in turn, and each is left out when one of those, or a requirement
/// already kept, covers it. The determinacy conditions here are requirements:
/// a block condition is never left out, and covers nothing.
pub fn prune(
    sys: &System,
    implied: &[Requirement],
    determinacy: Option<&[Requirement]>,
    call: &[Requirement],
) -> CompleteTemplate {
    marked(
        sys,
        candidates(sys, implied),
        determinacy.map(|d| candidates(sys, d)),
        candidates(sys, call),
    )
}

/// The cover rule's marks on written requirements ([`prune`]).
fn marked(
    sys: &System,
    implied: Vec<Candidate>,
    determinacy: Option<Vec<Candidate>>,
    call: Vec<Candidate>,
) -> CompleteTemplate {
    let mut kept: Vec<Cover> = Vec::new();
    for p in &sys.params {
        kept.push(Cover {
            operand: Expr::Name(p.name.clone()),
            guards: vec![],
            membership: p.membership.clone(),
        });
    }
    for v in &sys.vars {
        kept.push(Cover {
            operand: Expr::Name(v.name.clone()),
            guards: vec![],
            membership: v.membership.clone(),
        });
    }
    for d in &sys.requires {
        kept.push(Cover {
            operand: sys.expr(d.term),
            guards: d.when.iter().map(|r| sys.relation_expr(r)).collect(),
            membership: d.membership.clone(),
        });
    }
    let mut mark = |list: Vec<Candidate>| -> Vec<Item> {
        list.into_iter()
            .map(|c| {
                let pruned = kept.iter().any(|k| k.covers(&c.cover));
                let item = Item {
                    at: c.at,
                    membership: c.cover.membership.clone(),
                    when: c.cover.guards.clone(),
                    pruned,
                };
                if !pruned {
                    kept.push(c.cover);
                }
                item
            })
            .collect()
    };
    let implied = mark(implied);
    let determinacy = determinacy.map(|d| {
        mark(d)
            .into_iter()
            .map(|i| Determinacy::Requirement(Box::new(i)))
            .collect()
    });
    let call = mark(call);
    CompleteTemplate {
        implied,
        determinacy,
        call,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        determine::{
            determine,
            implemented_profile,
        },
        read::read_case,
        resolve::resolve_case,
    };

    fn template(text: &str) -> (Signature, CompleteTemplate) {
        let sys = resolve_case(&read_case(text).unwrap()).unwrap().system;
        let d = determine(&sys, &implemented_profile());
        (Signature::of(&sys), CompleteTemplate::of(&sys, &d))
    }

    fn requirements(t: &CompleteTemplate) -> Vec<Item> {
        t.determinacy
            .iter()
            .flatten()
            .map(|d| match d {
                Determinacy::Requirement(i) => (**i).clone(),
                Determinacy::Block(b) => panic!("a block: {b:?}"),
            })
            .collect()
    }

    fn lines(items: &[Item]) -> Vec<String> {
        items
            .iter()
            .map(|i| {
                let when: Vec<String> = i.when.iter().map(Expr::to_string).collect();
                format!(
                    "{} {} [{}]{}",
                    i.at,
                    i.membership,
                    when.join(", "),
                    if i.pruned { " pruned" } else { "" }
                )
            })
            .collect()
    }

    #[test]
    fn the_format_example_of_guards() {
        let (_, t) = template(
            "
contract:
  params: {t: {domain: rat}, k: {domain: rat}}
  for_some: {}
  yields: {y: [[$if, [$lt, k, 0], [$ratio, 1, t], [$pow, t, k]]]}
instances: {i: {t: 1, k: 1}}
",
        );
        assert_eq!(
            lines(&t.implied),
            [
                "yields.y[0] {domain: int, ge: 1} []",
                "yields.y[0].$if[1].$ratio[1] {domain: rat, ne: 0} [[$lt, k, 0]]",
                "yields.y[0].$if[2].$pow[0] {domain: rat, ne: 0} [[$ge, k, 0], [$lt, k, 0]] pruned",
                "yields.y[0].$if[2].$pow[1] {domain: int} [[$ge, k, 0]]",
            ]
        );
        // `$if`, `$lt` and `$pow` are above L0, and read only parameters: they
        // are evaluated forward, so L0 solves it, with no determinacy
        // condition.
        assert_eq!(t.determinacy, Some(vec![]));
    }

    #[test]
    fn declared_requirements_cover_and_the_signature() {
        let (sig, t) = template(
            "
contract:
  params: {tile: {domain: int_ge_1}, d: {domain: int}}
  for_some: {n: {domain: int, ge: 1}}
  let: {half: {be: [$ratio, n, 2], domain: int}, q: [$ratio, 1, d]}
  rules: {zz: [$eq, tile, 4], aa: [$eq, d, 2], wide: [$eq, n, tile]}
  requires: {nz: {term: d, domain: rat, ne: 0}, ordered: {term: [$sub, n, 1], domain: int, ge: 0}}
  accepts: {x: [n]}
  yields: {y: [n, half, tile, [$sub, n, 1]]}
instances: {i: {tile: 4, d: 2}}
",
        );
        assert_eq!(t.determinacy, Some(vec![]));
        assert_eq!(sig.rules, ["aa", "zz"]);
        assert_eq!(sig.requires, ["nz"]);
        assert_eq!(sig.params[0].1.to_string(), "{domain: int, ge: 1}");
        assert_eq!(
            lines(&t.implied),
            [
                "let.q.$ratio[1] {domain: rat, ne: 0} [] pruned",
                "yields.y[2] {domain: int, ge: 1} [] pruned",
            ]
        );
        assert_eq!(
            lines(&t.call),
            [
                "let.half {domain: int} []",
                "yields.y[0] {domain: int, ge: 1} [] pruned",
                "yields.y[1] {domain: int, ge: 1} []",
                "yields.y[3] {domain: int, ge: 1} []",
            ]
        );
    }

    #[test]
    fn rules_over_constants_alone_are_not_in_the_signature() {
        let (sig, _) = template(
            "
contract:
  params: {tile: {domain: int_ge_1}}
  for_some: {h: {domain: int_ge_1}}
  rules: {one_is_less: [$lt, 1, 2], tile_fits: [$le, tile, 64]}
  requires: {whole: {term: [$ratio, 4, 2], domain: int}, small: {term: [$mul, tile, 2], domain: int, le: 128}}
  accepts: {x: [h, [$mul, h, tile]]}
instances: {}
",
        );
        assert_eq!(sig.rules, ["tile_fits"]);
        assert_eq!(sig.requires, ["small"]);
    }

    #[test]
    fn no_determinacy_list_beyond_profile() {
        let (_, t) = template(
            "contract: {for_some: {h: {domain: int}, w: {domain: int}}, accepts: {a: [[$mul, h, w], [$add, h, w]]}}",
        );
        assert_eq!(t.determinacy, None);
    }

    #[test]
    fn block_conditions_are_published_in_path_order_and_never_pruned() {
        // blocks.yaml's: the block of a[0] and a[1] is singular where k is
        // -1; that of p[0] and p[1] is decided at the call. b[0]'s inversion
        // needs k too, and k's membership doesn't cover it.
        let (_, t) = template(
            "
contract:
  params: {k: {domain: int}}
  for_some: {h: {domain: int}, w: {domain: int}, n: {domain: int}, s: {domain: rat}, t: {domain: rat}, u: {domain: rat}}
  rules: {sum: [$eq, n, [$add, h, w]]}
  accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w], [$add, h, w]], p: [[$add, s, [$mul, [$sub, n, 5], t]], [$sub, s, t]], b: [[$mul, u, k]]}
instances: {}
",
        );
        let items: Vec<String> = t
            .determinacy
            .unwrap()
            .iter()
            .map(|d| match d {
                Determinacy::Requirement(i) => format!("{} pruned: {}", i.at, i.pruned),
                Determinacy::Block(b) => format!(
                    "{:?} {:?}",
                    b.block.iter().map(|p| p.to_string()).collect::<Vec<_>>(),
                    b.variables
                ),
            })
            .collect();
        assert_eq!(
            items,
            [
                "[\"accepts.a[0]\", \"accepts.a[1]\"] [\"h\", \"w\"]",
                "accepts.b[0].$mul[1] pruned: false",
            ]
        );
    }

    #[test]
    fn determinacy_conditions_are_published_and_pruned() {
        // format.md's example: tile's membership covers both conditions.
        let text = |tile: &str| {
            format!(
                "
contract:
  params: {{tile: {{domain: {tile}}}}}
  for_some: {{b: {{domain: int, ge: 1}}, h_win: {{domain: int, ge: 1}}, w_win: {{domain: int, ge: 1}}, c: {{domain: int, ge: 1}}}}
  accepts: {{a: [b, [$add, [$mul, h_win, tile], 2], [$add, [$mul, w_win, tile], 2], c]}}
  yields: {{b: [b, h_win, w_win, [$mul, c, 8]]}}
instances: {{}}
"
            )
        };
        let (_, t) = template(&text("int_ge_1"));
        assert_eq!(
            lines(&requirements(&t)),
            [
                "accepts.a[1].$add[0].$mul[1] {domain: rat, ne: 0} [] pruned",
                "accepts.a[2].$add[0].$mul[1] {domain: rat, ne: 0} [] pruned",
            ]
        );
        // With tile an int, nothing covers the first, and the first covers the
        // second.
        let (_, t) = template(&text("int"));
        assert_eq!(
            lines(&requirements(&t)),
            [
                "accepts.a[1].$add[0].$mul[1] {domain: rat, ne: 0} []",
                "accepts.a[2].$add[0].$mul[1] {domain: rat, ne: 0} [] pruned",
            ]
        );
    }

    #[test]
    fn existence_conditions_join_the_lists_and_are_pruned_by_the_cover_rule() {
        let text = |requires: &str| {
            format!(
                "
contract:
  params: {{n: {{domain: int, ge: 2}}}}
  for_some:
    b: {{domain: int}}
    gh: {{domain: int, ge: 1, witness: internal}}
    gw: {{domain: int, ge: 1, witness: internal}}
    g: {{domain: int, ge: 1, witness: internal}}
    k: {{domain: int, ge: 1, witness: internal}}
  let: {{tokens: [$mul, gh, gw]}}
  rules: {{fit: [$eq, n, [$mul, g, k]]}}
  requires: {{{requires}}}
  accepts: {{t: [b, tokens]}}
  yields: {{z: [tokens]}}
instances: {{}}
"
            )
        };
        // tokens' condition covers the yield that reads it; the product the
        // rule seals by n is an implied rule.
        let (_, t) = template(&text(""));
        assert_eq!(
            lines(&t.implied),
            ["rules.fit.$eq[1] {domain: int, ge: 1} []"]
        );
        assert_eq!(
            lines(&t.call),
            [
                "let.tokens {domain: int, ge: 1} []",
                "yields.z[0] {domain: int, ge: 1} [] pruned"
            ]
        );
        // A declared requirement covers the condition itself.
        let (_, t) = template(&text("big: {term: tokens, domain: int, ge: 4}"));
        assert_eq!(
            lines(&t.call),
            [
                "let.tokens {domain: int, ge: 1} [] pruned",
                "yields.z[0] {domain: int, ge: 1} [] pruned"
            ]
        );
    }
}
