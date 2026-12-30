//! # caliper-contracts-cli
//!
//! The `caliper` command line, and the conformance runner it runs.
//!
//! - [`conformance`]: find the corpus's cases and results, check the corpus,
//!   run each result at its own profile, and compare it under the
//!   implementation's guarantees.
//!
//! The binary's commands:
//!
//! - `caliper run CASE [PROFILE]`: print the case's result, at `PROFILE`
//!   (default the implementation's, `L5`).
//! - `caliper conformance DIR`: run the corpus under `DIR`; exits 1 when a
//!   result fails or the corpus is malformed.
//!
//! Each takes a target config: `--strategies LIST`, strategy names separated
//! by commas (`reference`, `factored`, `fast-reject`; default `reference`),
//! and `--select first|all` (default `first`).

pub mod conformance;
