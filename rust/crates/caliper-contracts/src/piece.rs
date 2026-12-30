//! Piecewise terms and their pieces, which L4 splits into cases.
//!
//! A **piecewise term** is a `$min`, a `$max`, an `$abs` or an `$if`
//! (`spec/levels.md`, L4). It is one of its [`Piece`]s wherever that piece's
//! guards hold. The guards of one term's pieces never hold together, and one
//! piece's always hold:
//!
//! - `[$if, p, e₁, e₂]` is `e₁` where `p` holds, and `e₂` where its negation
//!   does;
//! - `[$min, e₁, …, eₙ]` is `eᵢ` where `eᵢ` is less than each argument before
//!   it, and no greater than each after it, so a tie goes to the first;
//! - `[$max, e₁, …, eₙ]` likewise, with greater for less;
//! - `[$abs, e]` is `e` where `[$ge, e, 0]`, and `[$neg, e]` where `[$lt, e,
//!   0]`.
//!
//! A split makes the term one of its pieces in each case
//! ([`crate::determine`]): [`System::replaced`] gives the case's system, with
//! [`Piece::value`] for the term, a term of its own for `[$neg, e]`
//! ([`with_piece`]).

use crate::{
    expr::{
        Op,
        Rel,
    },
    rational::Rat,
    system::{
        Guard,
        GuardSide,
        System,
        Term,
        TermId,
        TermKind,
    },
};

/// What a piece is: one of the term's own operands, or, for `$abs`, its
/// operand's negation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PieceValue {
    /// A written operand of the piecewise term.
    Term(TermId),
    /// The negation of a written operand: `[$neg, e]`, for `[$abs, e]`.
    Neg(TermId),
}

/// A piece of a piecewise term: what the term is, where its guards hold.
#[derive(Clone, Debug, PartialEq)]
pub struct Piece {
    /// What the term is in the piece.
    pub value: PieceValue,
    /// Its guards, in the order `spec/levels.md` gives them: for `$min` and
    /// `$max`, one for each other argument, in argument order.
    pub guards: Vec<Guard>,
}

/// Whether a term is piecewise: a `$min`, a `$max`, an `$abs` or an `$if`.
pub fn is_piecewise(kind: &TermKind) -> bool {
    matches!(
        kind,
        TermKind::Op(Op::Min | Op::Max | Op::Abs, _) | TermKind::If(..)
    )
}

/// A piecewise term's pieces, in the order of `spec/levels.md`, L4; `None`
/// when the term is not piecewise.
///
/// ```
/// use caliper_contracts::{
///     piece::pieces,
///     read::read_case,
///     resolve::resolve_case,
/// };
///
/// let case = read_case("contract: {for_some: {a: {domain: int}, b: {domain: int}}, accepts: {x: [[$min, a, b]]}}").unwrap();
/// let sys = resolve_case(&case).unwrap().system;
/// let ps = pieces(&sys, sys.accepts[0].dims[0].term).unwrap();
/// let guards: Vec<Vec<String>> = ps
///     .iter()
///     .map(|p| p.guards.iter().map(|g| sys.print_guard(g)).collect())
///     .collect();
/// assert_eq!(guards, [["[$le, a, b]"], ["[$lt, b, a]"]]);
/// ```
pub fn pieces(
    sys: &System,
    t: TermId,
) -> Option<Vec<Piece>> {
    let side = GuardSide::Term;
    match &sys.term(t).kind {
        TermKind::Op(op @ (Op::Min | Op::Max), args) => {
            let (before, after) = match op {
                Op::Min => (Rel::Lt, Rel::Le),
                _ => (Rel::Gt, Rel::Ge),
            };
            Some(
                args.iter()
                    .enumerate()
                    .map(|(i, a)| Piece {
                        value: PieceValue::Term(*a),
                        guards: args
                            .iter()
                            .enumerate()
                            .filter(|(j, _)| *j != i)
                            .map(|(j, b)| Guard {
                                rel: if j < i { before } else { after },
                                lhs: side(*a),
                                rhs: side(*b),
                            })
                            .collect(),
                    })
                    .collect(),
            )
        }
        TermKind::Op(Op::Abs, args) => {
            let e = args[0];
            let against = |rel| Guard {
                rel,
                lhs: side(e),
                rhs: GuardSide::Const(Rat::zero()),
            };
            Some(vec![
                Piece {
                    value: PieceValue::Term(e),
                    guards: vec![against(Rel::Ge)],
                },
                Piece {
                    value: PieceValue::Neg(e),
                    guards: vec![against(Rel::Lt)],
                },
            ])
        }
        TermKind::If(r, a, b) => {
            let guard = |rel| Guard {
                rel,
                lhs: side(r.lhs),
                rhs: side(r.rhs),
            };
            Some(vec![
                Piece {
                    value: PieceValue::Term(*a),
                    guards: vec![guard(r.rel)],
                },
                Piece {
                    value: PieceValue::Term(*b),
                    guards: vec![guard(r.rel.negated())],
                },
            ])
        }
        _ => None,
    }
}

/// The system in which a piecewise term is one of its pieces, and the term
/// that stands for it there. `[$neg, e]` is a term of its own, at the
/// piecewise term's path, added to the system; any other piece is its
/// operand.
///
/// ```
/// use caliper_contracts::{
///     piece::{
///         pieces,
///         with_piece,
///     },
///     read::read_case,
///     resolve::resolve_case,
/// };
///
/// let case = read_case("contract: {for_some: {w: {domain: int}}, accepts: {x: [[$abs, [$sub, w, 4]]]}}").unwrap();
/// let sys = resolve_case(&case).unwrap().system;
/// let dim = sys.accepts[0].dims[0].term;
/// let ps = pieces(&sys, dim).unwrap();
/// let (case_sys, by) = with_piece(&sys, dim, ps[1].value);
/// assert_eq!(case_sys.print(case_sys.accepts[0].dims[0].term).to_string(), "[$neg, [$sub, w, 4]]");
/// assert_eq!(case_sys.term(by).at, sys.term(dim).at);
/// ```
pub fn with_piece(
    sys: &System,
    t: TermId,
    value: PieceValue,
) -> (System, TermId) {
    match value {
        PieceValue::Term(e) => (sys.replaced(t, e), e),
        PieceValue::Neg(e) => {
            let mut grown = sys.clone();
            let original = sys.term(t);
            let neg = grown.push_term(Term {
                at: original.at.clone(),
                kind: TermKind::Op(Op::Neg, vec![e]),
                bt: original.bt,
            });
            (grown.replaced(t, neg), neg)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        read::read_case,
        resolve::resolve_case,
    };

    fn system(text: &str) -> System {
        resolve_case(&read_case(text).unwrap()).unwrap().system
    }

    fn guards_of(text: &str) -> Vec<Vec<String>> {
        let sys = system(text);
        pieces(&sys, sys.accepts[0].dims[0].term)
            .unwrap()
            .iter()
            .map(|p| p.guards.iter().map(|g| sys.print_guard(g)).collect())
            .collect()
    }

    #[test]
    fn a_tie_goes_to_the_first_argument() {
        let max = guards_of(
            "contract: {for_some: {a: {domain: int}, b: {domain: int}, c: {domain: int}}, accepts: {x: [[$max, a, b, c]]}}",
        );
        assert_eq!(
            max,
            [
                vec!["[$ge, a, b]", "[$ge, a, c]"],
                vec!["[$gt, b, a]", "[$ge, b, c]"],
                vec!["[$gt, c, a]", "[$gt, c, b]"],
            ]
        );
    }

    #[test]
    fn an_if_s_pieces_are_its_branches_under_its_condition_and_its_negation() {
        let sys = system(
            "contract: {for_some: {a: {domain: int}}, accepts: {x: [[$if, [$lt, a, 3], [$add, a, 1], 2]]}}",
        );
        let dim = sys.accepts[0].dims[0].term;
        let ps = pieces(&sys, dim).unwrap();
        let printed: Vec<(String, String)> = ps
            .iter()
            .map(|p| {
                let PieceValue::Term(e) = p.value else {
                    panic!()
                };
                (sys.print(e).to_string(), sys.print_guard(&p.guards[0]))
            })
            .collect();
        assert_eq!(
            printed,
            [
                ("[$add, a, 1]".to_string(), "[$lt, a, 3]".to_string()),
                ("2".to_string(), "[$ge, a, 3]".to_string()),
            ]
        );
    }

    #[test]
    fn only_piecewise_terms_have_pieces() {
        let sys = system("contract: {for_some: {a: {domain: int}}, accepts: {x: [[$add, a, 1]]}}");
        let dim = sys.accepts[0].dims[0].term;
        assert!(!is_piecewise(&sys.term(dim).kind));
        assert_eq!(pieces(&sys, dim), None);
    }

    #[test]
    fn a_piece_replaces_every_reference_to_its_term() {
        let sys = system(
            "contract: {for_some: {a: {domain: int}}, let: {s: [$abs, a]}, accepts: {x: [s, [$add, s, 1]]}, yields: {y: [s]}}",
        );
        let abs = sys.syms[0].def;
        let ps = pieces(&sys, abs).unwrap();
        let (case_sys, by) = with_piece(&sys, abs, ps[1].value);
        assert_eq!(case_sys.syms[0].def, by);
        assert_eq!(case_sys.print(by).to_string(), "[$neg, a]");
        assert_eq!(case_sys.terms.len(), sys.terms.len() + 1);
        assert_eq!(case_sys.writes(by), None);
    }
}
