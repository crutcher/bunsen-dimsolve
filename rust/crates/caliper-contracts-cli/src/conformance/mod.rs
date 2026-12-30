//! The conformance runner (`spec/format.md`, The corpus;
//! `conformance/README.md`, Runners).
//!
//! The corpus is a tree of groups, each a folder of cases and groups ordered
//! by its `index.yaml`, nested at most two deep; each case is a folder of
//! files: `contract.yaml`, `instances.yaml`, `tests/<name>.yaml`,
//! `tests/index.yaml`, `normalized.yaml`, `resolved.yaml` and
//! `compiled.yaml`.
//!
//! - [`corpus`]: [`Corpus::load`] reads the folders and checks the corpus's own
//!   form; a case that keeps it assembles its case document and its expected
//!   results.
//! - [`check()`]: runs each case's results at their profiles, under a target
//!   config, and compares them with the files under this implementation's
//!   guarantees, giving a [`Report`].
//! - [`finding`]: each difference, a [`Finding`], with its [`Kind`] and its
//!   place.
//! - [`select`]: the [`Selector`]s that narrow a check to some cases and parts.

pub mod check;
pub mod corpus;
pub mod finding;
pub mod select;
#[cfg(test)]
mod testing;

pub use check::{
    CaseState,
    Options,
    Report,
    Skip,
    check,
};
pub use corpus::{
    CaseFiles,
    CaseFolder,
    CaseLevel,
    Compiled,
    Corpus,
    Entry,
    Group,
    Pin,
    TestFile,
};
pub use finding::{
    Finding,
    Kind,
};
pub use select::{
    Glob,
    Part,
    Selector,
};
