//! # caliper-contracts-cli
//!
//! The `caliper` command line, and the conformance runner it runs.
//!
//! - [`conformance`]: read the corpus's folders, check its own form, run each
//!   case's results at their own profiles, and compare them with the files
//!   under the implementation's guarantees.
//!
//! The binary's commands:
//!
//! - `caliper run CASE [PROFILE]`: print the case's result, at `PROFILE`
//!   (default the implementation's, `L5`).
//! - `caliper conformance DIR [SEL]...`: check the corpus under `DIR`, or the
//!   cases and parts the selectors name ([`conformance::Selector`]); exits 1 on
//!   any difference or a malformed corpus. `--only KIND`, repeated, reports
//!   only the kinds named, and `--format yaml` writes the differences as a YAML
//!   list.
//!
//! Each takes a target config: `--strategies LIST`, strategy names separated
//! by commas (`reference`, `factored`, `fast-reject`; default `reference`),
//! and `--select first|all` (default `first`).

pub mod conformance;
