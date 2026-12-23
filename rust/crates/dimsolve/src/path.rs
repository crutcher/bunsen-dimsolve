//! Paths into a case: document paths, term paths and parameter value paths.
//!
//! A [`Path`] is text (`spec/format.md`, Paths), compared as text by code
//! point: that is **path order**, the order in which results list `at`, and in
//! which the reference determination takes equations (`spec/levels.md`, L0).

use std::fmt;

/// A path into a case, or to a parameter's value.
///
/// Paths are ordered as text, by code point, so `x[10]` comes before `x[2]`.
///
/// ```
/// use dimsolve::path::Path;
///
/// let dim = Path::root()
///     .key("contract")
///     .key("accepts")
///     .key("a")
///     .index(1);
/// assert_eq!(dim.to_string(), "contract.accepts.a[1]");
/// assert_eq!(dim.arg(0).arg(1).to_string(), "contract.accepts.a[1]/0/1");
/// assert_eq!(Path::root().to_string(), "(root)");
/// assert_eq!(Path::value("tile").to_string(), "$values.tile");
/// assert!(Path::root().key("x").index(10) < Path::root().key("x").index(2));
/// ```
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Path(String);

impl Path {
    /// The whole document, written `(root)`.
    pub fn root() -> Path {
        Path(String::new())
    }

    /// The path to a parameter's value in an instance: `$values.<name>`.
    pub fn value(name: &str) -> Path {
        Path(format!("$values.{name}"))
    }

    /// The path to a key of the map at this path.
    pub fn key(
        &self,
        key: &str,
    ) -> Path {
        if self.0.is_empty() {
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

    /// The term path to argument `i` of the list expression at this path.
    pub fn arg(
        &self,
        i: usize,
    ) -> Path {
        Path(format!("{}/{i}", self.0))
    }

    /// Whether this is the whole document.
    pub fn is_root(&self) -> bool {
        self.0.is_empty()
    }

    /// The path as text, `(root)` for the whole document.
    pub fn as_text(&self) -> &str {
        if self.0.is_empty() { "(root)" } else { &self.0 }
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
        let a = Path::root().key("contract").key("accepts");
        let mut paths = [
            a.key("x").index(2),
            a.key("x").index(10),
            a.key("a").index(0).arg(1),
            a.key("a").index(0),
        ];
        paths.sort();
        let texts: Vec<_> = paths.iter().map(Path::to_string).collect();
        assert_eq!(
            texts,
            [
                "contract.accepts.a[0]",
                "contract.accepts.a[0]/1",
                "contract.accepts.x[10]",
                "contract.accepts.x[2]",
            ]
        );
    }
}
