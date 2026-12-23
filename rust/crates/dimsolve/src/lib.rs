//! # dimsolve
//!
//! A trial implementation of the dimsolve specification (`spec/` in this
//! repository): the satisfier for the dimension expressions in bunsen's shape
//! contracts. It exists to test the spec: to show that the spec can be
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
//! - [`sexp`]: expressions as written: operators, relations, the S-expression
//!   reader and printer.
//! - [`case`]: the tree of a case document.
//! - [`read`]: stage 1, from text to the tree.

pub mod case;
pub mod path;
pub mod problem;
pub mod profile;
pub mod rational;
pub mod read;
pub mod sexp;
pub mod yaml;
