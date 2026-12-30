//! # caliper-contracts
//!
//! A trial implementation of the caliper-contracts specification (`spec/` in
//! this repository): the satisfier for the dimension expressions in bunsen's
//! shape contracts. It exists to test the spec: to show that the spec can be
//! built from its text alone, and to find where it is ambiguous, incomplete or
//! too large.
//!
//! ## Modules
//!
//! - [`profile`]: levels, extensions, profiles and guarantees.
//! - [`rational`]: exact rationals, and number atoms.
//! - [`path`]: paths into a case, in path order.
//! - [`problem`]: what makes a case invalid.
//! - [`yaml`]: reading YAML by the spec's rules.
//! - [`expr`]: expressions as written: operators, relations, and the expression
//!   tree, read from YAML and written in one form.
//! - [`case`]: the tree of a case document.
//! - [`read`]: stage 1, from text to the tree.
//! - [`membership`]: memberships, and their named classes.
//! - [`system`]: the purified system: terms, binding times and requirements.
//! - [`eval`]: forward evaluation, with taint.
//! - [`resolve`]: stage 2, from the tree to the system.
//! - [`invert`]: how an equation defines an unknown by inversion, from L1, and
//!   through powers by exact roots and logs, from L5.
//! - [`latent`]: the `latent` extension: nodes sealed over internal variables,
//!   non-escape, and existence conditions.
//! - [`poly`]: polynomials and rational functions over symbols, and exact rank,
//!   for L2.
//! - [`affine`]: affine equations, their coefficients, and blocks, from L2,
//!   over the quotients and remainders of divisions from L3.
//! - [`dm`]: the Dulmage–Mendelsohn decomposition of equations and unknowns.
//! - [`piece`]: piecewise terms and their pieces, which L4 splits into cases.
//! - [`determine`]: stage 3, the reference determination, at L0 to L5.
//! - [`template`]: the signature, the complete template, and prune's marks.
//! - [`strategy`]: target configs, this implementation's strategies, and blocks
//!   factored at instantiate.
//! - [`process`]: the caller's operations: compile, instantiate and invoke,
//!   with each strategy's sections.
//! - [`doc`]: result documents, written, read back and compared by structure.
//! - [`result`]: a case's result, every stage run in turn.

pub mod affine;
pub mod case;
pub mod determine;
pub mod dm;
pub mod doc;
pub mod eval;
pub mod expr;
pub mod invert;
pub mod latent;
pub mod membership;
pub mod path;
pub mod piece;
pub mod poly;
pub mod problem;
pub mod process;
pub mod profile;
pub mod rational;
pub mod read;
pub mod resolve;
pub mod result;
pub mod strategy;
pub mod system;
pub mod template;
#[cfg(test)]
mod testing;
pub mod yaml;
