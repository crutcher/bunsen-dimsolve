//! Selectors: the cases, and the parts of each, that a check covers
//! (`conformance/README.md`, The reference's check).
//!
//! A [`Selector`] is a [`Glob`] over case ids, each a case's path from the
//! corpus's folder, such as `levels/l0/rounds`, and, after a colon, one
//! [`Part`] of each case it matches.

use std::fmt;

/// A glob: `*` matches any text, `/` included, `?` one character, and
/// `{a,b}` either alternative; every other character itself.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Glob {
    text: String,
    /// The glob with its alternatives expanded: patterns of `*`, `?` and
    /// characters alone.
    patterns: Vec<Vec<char>>,
}

impl Glob {
    /// Parses a glob.
    ///
    /// # Errors
    ///
    /// A message when a `{` has no `}`, or a `}` no `{`.
    ///
    /// ```
    /// use caliper_contracts_cli::conformance::Glob;
    ///
    /// let g = Glob::try_parse("l{2,3}/*_div?sor").unwrap();
    /// assert!(g.matches("l2/cancelled_divisor"));
    /// assert!(g.matches("l3/x/y_divisor"));
    /// assert!(!g.matches("l4/cancelled_divisor"));
    /// assert!(Glob::try_parse("l{2,3").is_err());
    /// ```
    pub fn try_parse(text: &str) -> Result<Glob, String> {
        let chars: Vec<char> = text.chars().collect();
        Ok(Glob {
            text: text.to_string(),
            patterns: expand(&chars).map_err(|e| format!("`{text}`: {e}"))?,
        })
    }

    /// Whether the glob matches a text, whole.
    pub fn matches(
        &self,
        text: &str,
    ) -> bool {
        let text: Vec<char> = text.chars().collect();
        self.patterns.iter().any(|p| wildcard(p, &text))
    }
}

impl fmt::Display for Glob {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        f.write_str(&self.text)
    }
}

/// A pattern's alternatives expanded: the first `{...}` at the top, each of
/// its alternatives in place, and the rest expanded in turn.
fn expand(p: &[char]) -> Result<Vec<Vec<char>>, &'static str> {
    let Some(open) = p.iter().position(|c| *c == '{') else {
        if p.contains(&'}') {
            return Err("a `}` with no `{`");
        }
        return Ok(vec![p.to_vec()]);
    };
    if p[..open].contains(&'}') {
        return Err("a `}` with no `{`");
    }
    // The matching `}`, and the top-level commas between.
    let mut depth = 0;
    let mut commas = Vec::new();
    let mut close = None;
    for (i, c) in p.iter().enumerate().skip(open) {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                if depth == 0 {
                    close = Some(i);
                    break;
                }
            }
            ',' if depth == 1 => commas.push(i),
            _ => {}
        }
    }
    let close = close.ok_or("a `{` with no `}`")?;
    let mut bounds = vec![open];
    bounds.extend(commas);
    bounds.push(close);
    let rest = expand(&p[close + 1..])?;
    let mut out = Vec::new();
    for w in bounds.windows(2) {
        for alt in expand(&p[w[0] + 1..w[1]])? {
            for tail in &rest {
                let mut v = p[..open].to_vec();
                v.extend(&alt);
                v.extend(tail);
                out.push(v);
            }
        }
    }
    Ok(out)
}

/// Whether a pattern of `*`, `?` and characters matches a text, whole.
fn wildcard(
    p: &[char],
    t: &[char],
) -> bool {
    // ok[j]: the pattern so far matches t[..j].
    let mut ok = vec![false; t.len() + 1];
    ok[0] = true;
    for c in p {
        let mut next = vec![false; t.len() + 1];
        match c {
            '*' => {
                let mut any = false;
                for j in 0..=t.len() {
                    any |= ok[j];
                    next[j] = any;
                }
            }
            _ => {
                for j in 0..t.len() {
                    next[j + 1] = ok[j] && (*c == '?' || *c == t[j]);
                }
            }
        }
        ok = next;
    }
    ok[t.len()]
}

/// The part of each case a selector names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Part {
    /// The whole case.
    All,
    /// `normalized.yaml`.
    Normalized,
    /// `resolved.yaml`, with each test's `resolved`.
    Resolved,
    /// `compiled.yaml`: what it shares, and every profile's entry, or one
    /// profile's, by its label.
    Compiled(Option<String>),
    /// The tests, or those whose names a glob matches.
    Tests(Option<Glob>),
}

/// A selector: the cases a glob matches, and a part of each.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Selector {
    /// The glob over case ids.
    pub cases: Glob,
    /// The part of each case.
    pub part: Part,
}

impl Selector {
    /// Parses a selector: a glob over case ids, then, after a colon, one of
    /// `normalized`, `resolved`, `compiled`, `compiled/<label>`, `tests` or
    /// `tests/<glob>`.
    ///
    /// # Errors
    ///
    /// A message when the glob or the part is not one of these.
    ///
    /// ```
    /// use caliper_contracts_cli::conformance::{
    ///     Part,
    ///     Selector,
    /// };
    ///
    /// let s = Selector::try_parse("l2/*:compiled/L2").unwrap();
    /// assert!(s.cases.matches("l2/rank"));
    /// assert_eq!(s.part, Part::Compiled(Some("L2".into())));
    /// assert!(Selector::try_parse("l2/rank:witness").is_err());
    /// ```
    pub fn try_parse(text: &str) -> Result<Selector, String> {
        let (cases, part) = match text.split_once(':') {
            None => (text, Part::All),
            Some((cases, part)) => {
                let part = match part {
                    "normalized" => Part::Normalized,
                    "resolved" => Part::Resolved,
                    "compiled" => Part::Compiled(None),
                    "tests" => Part::Tests(None),
                    _ => {
                        if let Some(label) = part.strip_prefix("compiled/") {
                            Part::Compiled(Some(label.to_string()))
                        } else if let Some(glob) = part.strip_prefix("tests/") {
                            Part::Tests(Some(Glob::try_parse(glob)?))
                        } else {
                            return Err(format!(
                                "`{text}`: `{part}` is not a part: normalized, resolved, \
                                 compiled, compiled/<label>, tests or tests/<glob>"
                            ));
                        }
                    }
                };
                (cases, part)
            }
        };
        Ok(Selector {
            cases: Glob::try_parse(cases)?,
            part,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn globs() {
        let g = |t: &str| Glob::try_parse(t).unwrap();
        assert!(g("*").matches("l0/rounds"));
        assert!(g("*").matches(""));
        assert!(g("l0/*").matches("l0/rounds"));
        assert!(!g("l0/*").matches("l1/rounds"));
        assert!(g("*/rounds").matches("l0/rounds"));
        assert!(g("l?/r*s").matches("l0/rounds"));
        assert!(!g("l?/r*s").matches("l10/rounds"));
        assert!(g("{l0,l1}/{a,b{c,d}}").matches("l1/bd"));
        assert!(!g("{l0,l1}/{a,b{c,d}}").matches("l1/b"));
        assert!(g("a{,b}").matches("a"));
        assert!(g("a{,b}").matches("ab"));
        assert!(Glob::try_parse("a}").is_err());
        assert!(Glob::try_parse("{a").is_err());
    }

    #[test]
    fn parts() {
        let p = |t: &str| Selector::try_parse(t).unwrap().part;
        assert_eq!(p("x"), Part::All);
        assert_eq!(p("x:normalized"), Part::Normalized);
        assert_eq!(p("x:resolved"), Part::Resolved);
        assert_eq!(p("x:compiled"), Part::Compiled(None));
        assert_eq!(p("x:tests"), Part::Tests(None));
        let Part::Tests(Some(g)) = p("x:tests/a*") else {
            panic!()
        };
        assert!(g.matches("apart"));
        assert!(Selector::try_parse("x:tests/{").is_err());
    }
}
