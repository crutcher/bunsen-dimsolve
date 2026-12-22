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

pub mod profile;
