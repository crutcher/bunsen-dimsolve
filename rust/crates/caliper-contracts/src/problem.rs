//! Problems: what makes a case invalid.
//!
//! Read and resolve report [`Problem`]s, each a [`ProblemCode`] at a [`Path`]
//! (`spec/format.md`, Problem codes). A set of them is kept as [`Problems`]:
//! ordered by `at`, then by code, each reported once.

use std::{
    collections::BTreeSet,
    fmt,
};

use crate::path::Path;

/// What is wrong at a path.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProblemCode {
    /// The document can't be read as YAML.
    Yaml,
    /// A YAML node of the wrong kind.
    WrongKind,
    /// A key that the format doesn't describe.
    UnknownKey,
    /// A required key is absent.
    MissingKey,
    /// In an expression, a string that is neither a number atom nor a name, a
    /// float, or a list that is empty or headed by no operator or relation;
    /// or a name position that does not hold a name.
    Syntax,
    /// A number position holds something else.
    NotANumber,
    /// A name that may not be used.
    ReservedName,
    /// A contract's `label` longer than 80 characters or with a line break,
    /// or a `label` or `description` with a control character other than,
    /// in a `description`, the line feed.
    TextForm,
    /// A name that is never defined.
    UnknownName,
    /// A name defined more than once in its namespace.
    DuplicateName,
    /// An operator with the wrong number of arguments.
    Arity,
    /// A relation where a value is needed, or a value where a relation is
    /// needed.
    RelationPosition,
    /// A `let` expression that uses a later sym, or itself.
    LetOrder,
    /// A membership that breaks its own rules.
    MembershipForm,
    /// Given values that don't match what they give.
    GivenMismatch,
    /// A constant outside the membership put on it.
    OperandDomain,
    /// A written rule or a declared requirement over constants alone that
    /// doesn't hold.
    NeverHolds,
    /// A number past the bound: one written in a case, or a constant's value.
    Bound,
}

impl ProblemCode {
    /// The code as a result writes it.
    ///
    /// ```
    /// use caliper_contracts::problem::ProblemCode;
    ///
    /// assert_eq!(ProblemCode::NotANumber.name(), "not_a_number");
    /// assert_eq!(ProblemCode::NeverHolds.name(), "never_holds");
    /// assert_eq!(ProblemCode::TextForm.name(), "text_form");
    /// assert_eq!(ProblemCode::Bound.name(), "bound");
    /// ```
    pub fn name(self) -> &'static str {
        match self {
            ProblemCode::Yaml => "yaml",
            ProblemCode::WrongKind => "wrong_kind",
            ProblemCode::UnknownKey => "unknown_key",
            ProblemCode::MissingKey => "missing_key",
            ProblemCode::Syntax => "syntax",
            ProblemCode::NotANumber => "not_a_number",
            ProblemCode::ReservedName => "reserved_name",
            ProblemCode::TextForm => "text_form",
            ProblemCode::UnknownName => "unknown_name",
            ProblemCode::DuplicateName => "duplicate_name",
            ProblemCode::Arity => "arity",
            ProblemCode::RelationPosition => "relation_position",
            ProblemCode::LetOrder => "let_order",
            ProblemCode::MembershipForm => "membership_form",
            ProblemCode::GivenMismatch => "given_mismatch",
            ProblemCode::OperandDomain => "operand_domain",
            ProblemCode::NeverHolds => "never_holds",
            ProblemCode::Bound => "bound",
        }
    }
}

impl fmt::Display for ProblemCode {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// One problem: a code at a path.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Problem {
    /// Where the problem is.
    pub at: Path,
    /// What it is.
    pub code: ProblemCode,
}

impl Ord for Problem {
    /// By `at`, then by the code's name.
    fn cmp(
        &self,
        other: &Problem,
    ) -> std::cmp::Ordering {
        (&self.at, self.code.name()).cmp(&(&other.at, other.code.name()))
    }
}

impl PartialOrd for Problem {
    fn partial_cmp(
        &self,
        other: &Problem,
    ) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// A set of problems, ordered by `at` then by code, each once.
///
/// ```
/// use caliper_contracts::{
///     path::Path,
///     problem::{
///         ProblemCode,
///         Problems,
///     },
/// };
///
/// let mut ps = Problems::default();
/// ps.add(Path::contract().key("b"), ProblemCode::Syntax);
/// ps.add(Path::contract().key("a"), ProblemCode::Syntax);
/// ps.add(Path::contract().key("a"), ProblemCode::Syntax);
/// let ats: Vec<String> = ps.iter().map(|p| p.at.to_string()).collect();
/// assert_eq!(ats, ["a", "b"]);
/// ```
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Problems(BTreeSet<Problem>);

impl Problems {
    /// Adds a problem; one already present is kept once.
    pub fn add(
        &mut self,
        at: Path,
        code: ProblemCode,
    ) {
        self.0.insert(Problem { at, code });
    }

    /// Adds every problem of another set.
    pub fn extend(
        &mut self,
        other: Problems,
    ) {
        self.0.extend(other.0);
    }

    /// Whether there are none.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// How many there are.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// The problems, in order.
    pub fn iter(&self) -> impl Iterator<Item = &Problem> {
        self.0.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn problems_order_by_path_then_code_name() {
        let mut ps = Problems::default();
        let a = Path::contract().key("a");
        ps.add(a.clone(), ProblemCode::Syntax);
        ps.add(a.clone(), ProblemCode::Arity);
        ps.add(Path::case(), ProblemCode::Yaml);
        let got: Vec<_> = ps
            .iter()
            .map(|p| (p.at.to_string(), p.code.name()))
            .collect();
        assert_eq!(
            got,
            [
                ("$case".to_string(), "yaml"),
                ("a".to_string(), "arity"),
                ("a".to_string(), "syntax"),
            ]
        );
    }
}
