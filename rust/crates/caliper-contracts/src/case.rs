//! The tree of a case document, as read gives it.
//!
//! [`Case`] is what [`read`](crate::read::read_case) gives: every position is of the right YAML kind, every expression is
//! an atom or a term with its operators' arities right, every number is a
//! number, and every name is a name. Nothing here knows what a name refers to:
//! that is resolve's. Every item keeps its [`Path`], so a later stage reports
//! at a path into the case (`spec/stages.md`, rule 4).
//!
//! A [`Contract`] may give a name, a [`Label`] and a [`Description`]. They
//! describe the contract and have no meaning for a solve: read checks them
//! and keeps them here, and resolve leaves them out of the system
//! (`spec/format.md`, `contract`, Text).
//!
//! An [`Instance`]'s values are its caller's, so read keeps the problems in
//! them with the instance, not the case (`spec/format.md`, `instances`): an
//! instance read with problems holds them in place of its values.

use std::fmt;

use crate::{
    expr::Expr,
    path::Path,
    problem::Problems,
    rational::Rat,
};

/// A value at a path.
#[derive(Clone, Debug, PartialEq)]
pub struct Located<T> {
    /// Where it is written.
    pub at: Path,
    /// What is written there.
    pub value: T,
}

/// A named entry of a map: its name, its path, and its value.
#[derive(Clone, Debug, PartialEq)]
pub struct Entry<T> {
    /// The entry's key: a name.
    pub name: String,
    /// The entry's path.
    pub at: Path,
    /// The entry's value.
    pub value: T,
}

/// A whole case: a contract, its instances, and its invocations.
#[derive(Clone, Debug, PartialEq)]
pub struct Case {
    /// The contract.
    pub contract: Contract,
    /// The instances, when the case has the key `instances`.
    pub instances: Option<Vec<Entry<Instance>>>,
    /// The invocations, in document order.
    pub invocations: Vec<Entry<Invocation>>,
}

/// A contract, as written.
#[derive(Clone, Debug, PartialEq, Default)]
pub struct Contract {
    /// `name`: the contract's name, in no namespace.
    pub name: Option<Located<String>>,
    /// `label`: a one-line title.
    pub label: Option<Located<Label>>,
    /// `description`: free text over any number of lines.
    pub description: Option<Located<Description>>,
    /// The parameters, when the contract has the key `params`.
    pub params: Option<Vec<Entry<MembershipDecl>>>,
    /// The `for_some` variables.
    pub for_some: Vec<Entry<MembershipDecl>>,
    /// The `let` syms, in order.
    pub lets: Vec<Entry<LetDecl>>,
    /// The rules.
    pub rules: Vec<Entry<Expr>>,
    /// The declared requirements.
    pub requires: Vec<Entry<RequireDecl>>,
    /// The accepted shapes.
    pub accepts: Vec<Entry<Vec<Located<Expr>>>>,
    /// The yielded shapes.
    pub yields: Vec<Entry<Vec<Located<Expr>>>>,
}

/// Why a string is no [`Label`] or [`Description`]: the problem is
/// `text_form` (`spec/format.md`, Text).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TextFormError {
    /// A label longer than [`Label::MAX_CHARS`] characters: this many.
    TooLong(usize),
    /// A control character, U+0000 to U+001F or U+007F to U+009F, other
    /// than the line feed in a description.
    Control(char),
}

impl fmt::Display for TextFormError {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        match self {
            TextFormError::TooLong(n) => write!(
                f,
                "a label of {n} characters, past the limit of {}",
                Label::MAX_CHARS
            ),
            TextFormError::Control(c) => {
                write!(f, "the control character U+{:04X}", u32::from(*c))
            }
        }
    }
}

impl std::error::Error for TextFormError {}

/// Whether a character is a control character by the text rules: U+0000 to
/// U+001F, or U+007F to U+009F.
fn is_control(c: char) -> bool {
    matches!(c, '\u{0}'..='\u{1f}' | '\u{7f}'..='\u{9f}')
}

/// A contract's `label`: a one-line title, of at most [`Label::MAX_CHARS`]
/// characters (Unicode code points), with no control character, and so no
/// line break.
///
/// ```
/// use caliper_contracts::case::{
///     Label,
///     TextFormError,
/// };
///
/// let label = Label::try_new("Padding: n ≥ 1").unwrap();
/// assert_eq!(label.as_str(), "Padding: n ≥ 1");
///
/// assert_eq!(
///     Label::try_new("two\nlines"),
///     Err(TextFormError::Control('\n'))
/// );
/// assert!(Label::try_new(&"é".repeat(80)).is_ok());
/// assert_eq!(
///     Label::try_new(&"é".repeat(81)),
///     Err(TextFormError::TooLong(81))
/// );
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Label(String);

impl Label {
    /// The most characters a label holds.
    pub const MAX_CHARS: usize = 80;

    /// The label, when the string keeps the rules.
    ///
    /// # Errors
    ///
    /// The first rule the string breaks: a control character, or a length
    /// past [`Label::MAX_CHARS`].
    pub fn try_new(text: &str) -> Result<Label, TextFormError> {
        if let Some(c) = text.chars().find(|c| is_control(*c)) {
            return Err(TextFormError::Control(c));
        }
        let n = text.chars().count();
        if n > Label::MAX_CHARS {
            return Err(TextFormError::TooLong(n));
        }
        Ok(Label(text.to_string()))
    }

    /// The label's text.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// A contract's `description`: free text over any number of lines, with no
/// control character but the line feed.
///
/// ```
/// use caliper_contracts::case::{
///     Description,
///     TextFormError,
/// };
///
/// let text = "The yielded dim.\n\nOne past the accepted one.\n";
/// assert_eq!(Description::try_new(text).unwrap().as_str(), text);
///
/// assert_eq!(
///     Description::try_new("a\tb"),
///     Err(TextFormError::Control('\t'))
/// );
/// assert_eq!(
///     Description::try_new("a\r\nb"),
///     Err(TextFormError::Control('\r'))
/// );
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Description(String);

impl Description {
    /// The description, when the string keeps the rules.
    ///
    /// # Errors
    ///
    /// The first control character other than the line feed.
    pub fn try_new(text: &str) -> Result<Description, TextFormError> {
        match text.chars().find(|c| *c != '\n' && is_control(*c)) {
            Some(c) => Err(TextFormError::Control(c)),
            None => Ok(Description(text.to_string())),
        }
    }

    /// The description's text.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// A membership's keys, as written. Their rules are checked by resolve.
#[derive(Clone, Debug, PartialEq, Default)]
pub struct MembershipDecl {
    /// `domain`: a word.
    pub domain: Option<Located<String>>,
    /// `ge`.
    pub ge: Option<Located<Rat>>,
    /// `gt`.
    pub gt: Option<Located<Rat>>,
    /// `le`.
    pub le: Option<Located<Rat>>,
    /// `lt`.
    pub lt: Option<Located<Rat>>,
    /// `ne`: a number, or a list of numbers.
    pub ne: Option<Located<ExcludedDecl>>,
    /// `mod`.
    pub modulus: Option<Located<Rat>>,
    /// `rem`.
    pub rem: Option<Located<Rat>>,
    /// `witness`: a word, `public` or `internal` when it is well formed.
    pub witness: Option<Located<String>>,
}

/// A membership's `ne`, as written: a number, or a YAML list of numbers.
/// Resolve checks that a list holds at least two, in increasing order.
#[derive(Clone, Debug, PartialEq)]
pub enum ExcludedDecl {
    /// A number.
    One(Rat),
    /// A list of numbers, in the order written.
    List(Vec<Rat>),
}

/// A `let` entry: its expression, and its membership when it is written as a
/// map with `be`.
#[derive(Clone, Debug, PartialEq)]
pub struct LetDecl {
    /// The definition, at the entry's path, or at its `be`.
    pub be: Located<Expr>,
    /// The membership, for a map with `be`.
    pub membership: Option<MembershipDecl>,
}

/// A declared requirement: a term, its guards, and its membership.
#[derive(Clone, Debug, PartialEq)]
pub struct RequireDecl {
    /// `term`.
    pub term: Located<Expr>,
    /// `when`: its guards, in order.
    pub when: Vec<Located<Expr>>,
    /// The membership's keys.
    pub membership: MembershipDecl,
}

/// An instance: a value for each parameter, or the problems read found in
/// them, each at a path inside the instance.
#[derive(Clone, Debug, PartialEq)]
pub struct Instance {
    /// The values, in document order; or the instance's own problems, when
    /// read found some.
    pub values: Result<Vec<Entry<Rat>>, Problems>,
}

/// An invocation: its instance, and the values of the accepted shapes.
#[derive(Clone, Debug, PartialEq)]
pub struct Invocation {
    /// `instance`, when written.
    pub instance: Option<Located<String>>,
    /// The given shapes, in document order.
    pub shapes: Vec<Entry<Vec<Rat>>>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_label_is_counted_in_code_points() {
        // Each of these is one code point and several bytes.
        for c in ["a", "é", "≥", "語", "🦀"] {
            assert!(Label::try_new(&c.repeat(80)).is_ok(), "{c}");
            assert_eq!(
                Label::try_new(&c.repeat(81)),
                Err(TextFormError::TooLong(81)),
                "{c}"
            );
        }
        assert!(Label::try_new("").is_ok());
    }

    #[test]
    fn the_control_characters_are_c0_del_and_c1() {
        for c in [
            '\u{0}', '\t', '\n', '\r', '\u{1f}', '\u{7f}', '\u{85}', '\u{9f}',
        ] {
            let text = format!("a{c}b");
            assert_eq!(Label::try_new(&text), Err(TextFormError::Control(c)));
            let expected = if c == '\n' {
                Ok(())
            } else {
                Err(TextFormError::Control(c))
            };
            assert_eq!(Description::try_new(&text).map(|_| ()), expected);
        }
        // Next to the control ranges, and the Unicode line and paragraph
        // separators, which are no control characters.
        for c in [' ', '~', '\u{a0}', '\u{2028}', '\u{2029}', '\u{feff}'] {
            let text = format!("a{c}b");
            assert!(Label::try_new(&text).is_ok(), "{c:?}");
            assert!(Description::try_new(&text).is_ok(), "{c:?}");
        }
    }

    #[test]
    fn a_control_character_is_found_before_the_length() {
        let text = format!("{}\n", "a".repeat(90));
        assert_eq!(Label::try_new(&text), Err(TextFormError::Control('\n')));
    }

    #[test]
    fn errors_name_what_breaks_the_rules() {
        assert_eq!(
            TextFormError::TooLong(81).to_string(),
            "a label of 81 characters, past the limit of 80"
        );
        assert_eq!(
            TextFormError::Control('\t').to_string(),
            "the control character U+0009"
        );
    }
}
