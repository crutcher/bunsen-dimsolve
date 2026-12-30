//! Paths into a case: contract paths, term paths, a caller's values and the
//! case outside the contract.
//!
//! A [`Path`] is text (`spec/format.md`, Paths), compared as text by code
//! point: that is **path order**, the order in which results list `at`, and in
//! which the reference determination takes equations (`spec/levels.md`, L0).
//!
//! Paths are contract-relative. A path into the contract starts at one of its
//! sections, with no root: [`Path::contract`] is the contract as a whole, and
//! a key of it is a section, `accepts` or `for_some`. A term path adds a step,
//! `.op[i]`, for each list it steps into ([`Path::step`]). A path outside the
//! contract starts with `$`: a caller's values, [`Path::value`] and
//! [`Path::accept`], and the case document, [`Path::case`].

use std::fmt;

/// The contract as a whole, as a case document holds it.
const CONTRACT: &str = "$case.contract";

/// A path into a case, or to a caller's value.
///
/// Paths are ordered as text, by code point, so `x[10]` comes before `x[2]`,
/// and a path starting with `$` before a path into the contract.
///
/// ```
/// use caliper_contracts::path::Path;
///
/// let dim = Path::contract().key("accepts").key("a").index(1);
/// assert_eq!(dim.to_string(), "accepts.a[1]");
/// assert_eq!(
///     dim.step("$add", 0).step("$mul", 1).to_string(),
///     "accepts.a[1].$add[0].$mul[1]"
/// );
/// assert_eq!(Path::contract().to_string(), "$case.contract");
/// assert_eq!(Path::case().key("instances").to_string(), "$case.instances");
/// assert_eq!(Path::values().to_string(), "$values");
/// assert_eq!(Path::value("tile").to_string(), "$values.tile");
/// assert_eq!(Path::accept("x", 0).to_string(), "$accept.x[0]");
/// let x = Path::contract().key("x");
/// assert!(x.index(10) < x.index(2));
/// ```
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Path(String);

impl Path {
    /// The case document as a whole, written `$case`. Its keys are the case's
    /// keys outside the contract: `$case.instances`.
    pub fn case() -> Path {
        Path("$case".to_string())
    }

    /// The contract as a whole, written `$case.contract`. Its keys are the
    /// contract's sections, with no root: `accepts`, `for_some`.
    pub fn contract() -> Path {
        Path(CONTRACT.to_string())
    }

    /// A caller's parameter values as a whole, written `$values`: the path of
    /// a parameter missing from them.
    pub fn values() -> Path {
        Path("$values".to_string())
    }

    /// The path to a parameter's value in an instance: `$values.<name>`.
    pub fn value(name: &str) -> Path {
        Path::values().key(name)
    }

    /// The path to the value given for an accepted dim: `$accept.<shape>[i]`.
    pub fn accept(
        shape: &str,
        i: usize,
    ) -> Path {
        Path(format!("$accept.{shape}[{i}]"))
    }

    /// The path to a key of the map at this path. A key of the contract as a
    /// whole is a section, and its path is the key alone.
    pub fn key(
        &self,
        key: &str,
    ) -> Path {
        if self.0 == CONTRACT {
            Path(key.to_string())
        } else {
            Path(format!("{}.{key}", self.0))
        }
    }

    /// The path to an item of the list at this path.
    pub fn index(
        &self,
        i: usize,
    ) -> Path {
        Path(format!("{}[{i}]", self.0))
    }

    /// The term path to argument `i` of the term at this path, whose
    /// operator or relation is `op`:
    /// `.op[i]`, with `i` counted from 0, the operator not counted.
    pub fn step(
        &self,
        op: &str,
        i: usize,
    ) -> Path {
        Path(format!("{}.{op}[{i}]", self.0))
    }

    /// The path as text.
    pub fn as_text(&self) -> &str {
        &self.0
    }
}

impl Ord for Path {
    /// Path order: the paths' text, compared by code point.
    fn cmp(
        &self,
        other: &Path,
    ) -> std::cmp::Ordering {
        self.as_text().cmp(other.as_text())
    }
}

impl PartialOrd for Path {
    fn partial_cmp(
        &self,
        other: &Path,
    ) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Path {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        f.write_str(self.as_text())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths_order_as_text() {
        let a = Path::contract().key("accepts");
        let mut paths = [
            a.key("x").index(2),
            a.key("x").index(10),
            a.key("a").index(0).step("$add", 1),
            a.key("a").index(0),
            Path::case().key("instances"),
            Path::value("k"),
            Path::contract(),
        ];
        paths.sort();
        let texts: Vec<_> = paths.iter().map(Path::to_string).collect();
        assert_eq!(
            texts,
            [
                "$case.contract",
                "$case.instances",
                "$values.k",
                "accepts.a[0]",
                "accepts.a[0].$add[1]",
                "accepts.x[10]",
                "accepts.x[2]",
            ]
        );
    }

    #[test]
    fn a_section_has_no_root() {
        assert_eq!(
            Path::contract().key("let").key("s").key("be").as_text(),
            "let.s.be"
        );
        assert_eq!(
            Path::case()
                .key("invocations")
                .key("lost")
                .key("instance")
                .as_text(),
            "$case.invocations.lost.instance"
        );
        assert_eq!(
            Path::contract()
                .key("rules")
                .key("r")
                .step("$eq", 1)
                .as_text(),
            "rules.r.$eq[1]"
        );
    }
}
