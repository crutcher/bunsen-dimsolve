//! # dimsolve-cli
//!
//! The `dimsolve` command line, and the conformance runner it runs.
//!
//! - [`conformance`]: find the corpus's cases and results, check the corpus,
//!   run each result at its own profile, and compare it under the
//!   implementation's guarantees.
//!
//! The binary's commands:
//!
//! - `dimsolve run CASE [PROFILE]`: print the case's result, at `PROFILE`
//!   (default the implementation's, `L1`).
//! - `dimsolve conformance DIR`: run the corpus under `DIR`; exits 1 when a
//!   result fails or the corpus is malformed.

pub mod conformance;
