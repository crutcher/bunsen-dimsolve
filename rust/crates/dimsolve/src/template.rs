//! The signature, the complete template, and prune's marks.
//!
//! The **complete template** (`spec/stages.md`) is what the contract requires,
//! written out in full: the implied rules, checked at instantiate; the
//! determinacy conditions of the reference's inversions, when the determination
//! is solvable (none at L0), checked at instantiate too; and the call
//! requirements, checked at invoke. [`prune`] marks the items the
//! cover rule leaves out: what is left is the pruned template. The marks never
//! change which checks run, or what they report.

use crate::{
    determine::Determination,
    membership::Membership,
    path::Path,
    system::{
        Requirement,
        System,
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
    /// Its guards, printed, outermost first.
    pub when: Vec<String>,
    /// Whether the cover rule leaves it out.
    pub pruned: bool,
}

/// The complete template, with prune's marks.
#[derive(Clone, Debug, PartialEq)]
pub struct CompleteTemplate {
    /// The implied rules, in path order.
    pub implied: Vec<Item>,
    /// The determinacy conditions, in path order; `None` when the determination
    /// is not solvable.
    pub determinacy: Option<Vec<Item>>,
    /// The call requirements, in path order.
    pub call: Vec<Item>,
}

impl CompleteTemplate {
    /// The complete template of a system under its determination, with prune's
    /// marks.
    ///
    /// ```
    /// use dimsolve::{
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
    ///         ("contract.yields.y[0]".to_string(), true),
    ///         ("contract.yields.y[1]".to_string(), false)
    ///     ]
    /// );
    /// ```
    pub fn of(
        sys: &System,
        determination: &Determination,
    ) -> CompleteTemplate {
        let determinacy: Option<Vec<Requirement>> = match determination {
            Determination::Solvable(r) => {
                let mut list: Vec<Requirement> = r
                    .conditions(sys)
                    .into_iter()
                    .map(|c| c.requirement)
                    .collect();
                // One requirement on an operand, though two inversions may
                // step past it through a sym they share.
                list.dedup_by(|a, b| a.at == b.at);
                Some(list)
            }
            _ => None,
        };
        prune(sys, &sys.implied, determinacy.as_deref(), &sys.call)
    }
}

/// A candidate for the cover rule: an operand printed, its guards printed, and
/// its membership.
struct Cover {
    operand: String,
    guards: Vec<String>,
    membership: Membership,
}

impl Cover {
    fn of(
        sys: &System,
        r: &Requirement,
    ) -> Cover {
        Cover {
            operand: sys.print_operand(r.operand),
            guards: r.guards.iter().map(|g| sys.print_guard(g)).collect(),
            membership: r.membership.clone(),
        }
    }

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

/// The cover rule (`spec/stages.md`, prune): each parameter's and variable's
/// membership, on its name, and each declared requirement, cover; then the
/// implied rules, the determinacy conditions and the call requirements are
/// taken in turn, and each is left out when one of those, or a requirement
/// already kept, covers it.
pub fn prune(
    sys: &System,
    implied: &[Requirement],
    determinacy: Option<&[Requirement]>,
    call: &[Requirement],
) -> CompleteTemplate {
    let mut kept: Vec<Cover> = Vec::new();
    for p in &sys.params {
        kept.push(Cover {
            operand: p.name.clone(),
            guards: vec![],
            membership: p.membership.clone(),
        });
    }
    for v in &sys.vars {
        kept.push(Cover {
            operand: v.name.clone(),
            guards: vec![],
            membership: v.membership.clone(),
        });
    }
    for d in &sys.requires {
        kept.push(Cover {
            operand: sys.print(d.term).to_string(),
            guards: d.when.iter().map(|r| sys.print_relation(r)).collect(),
            membership: d.membership.clone(),
        });
    }
    let mut mark = |list: &[Requirement]| -> Vec<Item> {
        list.iter()
            .map(|r| {
                let c = Cover::of(sys, r);
                let pruned = kept.iter().any(|k| k.covers(&c));
                let item = Item {
                    at: r.at.clone(),
                    membership: r.membership.clone(),
                    when: c.guards.clone(),
                    pruned,
                };
                if !pruned {
                    kept.push(c);
                }
                item
            })
            .collect()
    };
    let implied = mark(implied);
    let determinacy = determinacy.map(&mut mark);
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

    fn lines(items: &[Item]) -> Vec<String> {
        items
            .iter()
            .map(|i| {
                format!(
                    "{} {} {:?}{}",
                    i.at,
                    i.membership,
                    i.when,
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
  yields: {y: [(if (< k 0) (/ 1 t) (^ t k))]}
instances: {i: {t: 1, k: 1}}
",
        );
        assert_eq!(
            lines(&t.implied),
            [
                "contract.yields.y[0] {domain: int, ge: 1} []",
                "contract.yields.y[0]/1/1 {domain: rat, ne: 0} [\"(< k 0)\"]",
                "contract.yields.y[0]/2/0 {domain: rat, ne: 0} [\"(>= k 0)\", \"(< k 0)\"] pruned",
                "contract.yields.y[0]/2/1 {domain: int} [\"(>= k 0)\"]",
            ]
        );
        // `if`, `<` and `^` are above L0, and read only parameters: they are
        // evaluated forward, so L0 solves it, with no determinacy condition.
        assert_eq!(t.determinacy, Some(vec![]));
    }

    #[test]
    fn declared_requirements_cover_and_the_signature() {
        let (sig, t) = template(
            "
contract:
  params: {tile: {domain: int_ge_1}, d: {domain: int}}
  for_some: {n: {domain: int, ge: 1}}
  let: {half: {be: (/ n 2), domain: int}, q: (/ 1 d)}
  rules: {zz: (= tile 4), aa: (= d 2), wide: (= n tile)}
  requires: {nz: {term: d, domain: rat, ne: 0}, ordered: {term: (- n 1), domain: int, ge: 0}}
  accepts: {x: [n]}
  yields: {y: [n, half, tile, (- n 1)]}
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
                "contract.let.q/1 {domain: rat, ne: 0} [] pruned",
                "contract.yields.y[2] {domain: int, ge: 1} [] pruned",
            ]
        );
        assert_eq!(
            lines(&t.call),
            [
                "contract.let.half {domain: int} []",
                "contract.yields.y[0] {domain: int, ge: 1} [] pruned",
                "contract.yields.y[1] {domain: int, ge: 1} []",
                "contract.yields.y[3] {domain: int, ge: 1} []",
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
  rules: {one_is_less: (< 1 2), tile_fits: (<= tile 64)}
  requires: {whole: {term: (/ 4 2), domain: int}, small: {term: (* tile 2), domain: int, le: 128}}
  accepts: {x: [h, (* h tile)]}
instances: {}
",
        );
        assert_eq!(sig.rules, ["tile_fits"]);
        assert_eq!(sig.requires, ["small"]);
    }

    #[test]
    fn no_determinacy_list_beyond_profile() {
        let (_, t) = template("contract: {for_some: {h: {domain: int}}, accepts: {a: [(+ h h)]}}");
        assert_eq!(t.determinacy, None);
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
  accepts: {{a: [b, (+ (* h_win tile) 2), (+ (* w_win tile) 2), c]}}
  yields: {{b: [b, h_win, w_win, (* c 8)]}}
instances: {{}}
"
            )
        };
        let (_, t) = template(&text("int_ge_1"));
        assert_eq!(
            lines(t.determinacy.as_deref().unwrap()),
            [
                "contract.accepts.a[1]/0/1 {domain: rat, ne: 0} [] pruned",
                "contract.accepts.a[2]/0/1 {domain: rat, ne: 0} [] pruned",
            ]
        );
        // With tile an int, nothing covers the first, and the first covers the
        // second.
        let (_, t) = template(&text("int"));
        assert_eq!(
            lines(t.determinacy.as_deref().unwrap()),
            [
                "contract.accepts.a[1]/0/1 {domain: rat, ne: 0} []",
                "contract.accepts.a[2]/0/1 {domain: rat, ne: 0} [] pruned",
            ]
        );
    }
}
