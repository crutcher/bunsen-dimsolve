//! The tree of a case document, as read gives it.
//!
//! [`Case`] is what [`read`](crate::read::read_case) gives: every position is of the right YAML kind, every expression is
//! an atom or a term with its operators' arities right, every number is a
//! number, and every name is a name. Nothing here knows what a name refers to:
//! that is resolve's. Every item keeps its [`Path`], so a later stage reports
//! at a path into the case (`spec/stages.md`, rule 4).
//!
//! An [`Instance`]'s values are its caller's, so read keeps the problems in
//! them with the instance, not the case (`spec/format.md`, `instances`): an
//! instance read with problems holds them in place of its values.

use crate::{
    expr::Expr,
    path::Path,
    problem::Problems,
    rational::Rat,
};

/// A value at a path.
#[derive(Clone, Debug, PartialEq)]
pub struct Located<T> {
    /// Where it is written.
    pub at: Path,
    /// What is written there.
    pub value: T,
}

/// A named entry of a map: its name, its path, and its value.
#[derive(Clone, Debug, PartialEq)]
pub struct Entry<T> {
    /// The entry's key: a name.
    pub name: String,
    /// The entry's path.
    pub at: Path,
    /// The entry's value.
    pub value: T,
}

/// A whole case: a contract, its instances, and its invocations.
#[derive(Clone, Debug, PartialEq)]
pub struct Case {
    /// The contract.
    pub contract: Contract,
    /// The instances, when the case has the key `instances`.
    pub instances: Option<Vec<Entry<Instance>>>,
    /// The invocations, in document order.
    pub invocations: Vec<Entry<Invocation>>,
}

/// A contract, as written.
#[derive(Clone, Debug, PartialEq, Default)]
pub struct Contract {
    /// The parameters, when the contract has the key `params`.
    pub params: Option<Vec<Entry<MembershipDecl>>>,
    /// The `for_some` variables.
    pub for_some: Vec<Entry<MembershipDecl>>,
    /// The `let` syms, in order.
    pub lets: Vec<Entry<LetDecl>>,
    /// The rules.
    pub rules: Vec<Entry<Expr>>,
    /// The declared requirements.
    pub requires: Vec<Entry<RequireDecl>>,
    /// The accepted shapes.
    pub accepts: Vec<Entry<Vec<Located<Expr>>>>,
    /// The yielded shapes.
    pub yields: Vec<Entry<Vec<Located<Expr>>>>,
}

/// A membership's keys, as written. Their rules are checked by resolve.
#[derive(Clone, Debug, PartialEq, Default)]
pub struct MembershipDecl {
    /// `domain`: a word.
    pub domain: Option<Located<String>>,
    /// `ge`.
    pub ge: Option<Located<Rat>>,
    /// `gt`.
    pub gt: Option<Located<Rat>>,
    /// `le`.
    pub le: Option<Located<Rat>>,
    /// `lt`.
    pub lt: Option<Located<Rat>>,
    /// `ne`: a number, or a list of numbers.
    pub ne: Option<Located<ExcludedDecl>>,
    /// `mod`.
    pub modulus: Option<Located<Rat>>,
    /// `rem`.
    pub rem: Option<Located<Rat>>,
    /// `witness`: a word, `public` or `internal` when it is well formed.
    pub witness: Option<Located<String>>,
}

/// A membership's `ne`, as written: a number, or a YAML list of numbers.
/// Resolve checks that a list holds at least two, in increasing order.
#[derive(Clone, Debug, PartialEq)]
pub enum ExcludedDecl {
    /// A number.
    One(Rat),
    /// A list of numbers, in the order written.
    List(Vec<Rat>),
}

/// A `let` entry: its expression, and its membership when it is written as a
/// map with `be`.
#[derive(Clone, Debug, PartialEq)]
pub struct LetDecl {
    /// The definition, at the entry's path, or at its `be`.
    pub be: Located<Expr>,
    /// The membership, for a map with `be`.
    pub membership: Option<MembershipDecl>,
}

/// A declared requirement: a term, its guards, and its membership.
#[derive(Clone, Debug, PartialEq)]
pub struct RequireDecl {
    /// `term`.
    pub term: Located<Expr>,
    /// `when`: its guards, in order.
    pub when: Vec<Located<Expr>>,
    /// The membership's keys.
    pub membership: MembershipDecl,
}

/// An instance: a value for each parameter, or the problems read found in
/// them, each at a path inside the instance.
#[derive(Clone, Debug, PartialEq)]
pub struct Instance {
    /// The values, in document order; or the instance's own problems, when
    /// read found some.
    pub values: Result<Vec<Entry<Rat>>, Problems>,
}

/// An invocation: its instance, and the values of the accepted shapes.
#[derive(Clone, Debug, PartialEq)]
pub struct Invocation {
    /// `instance`, when written.
    pub instance: Option<Located<String>>,
    /// The given shapes, in document order.
    pub shapes: Vec<Entry<Vec<Rat>>>,
}
