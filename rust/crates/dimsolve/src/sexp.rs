//! Expressions as written: the S-expression reader and printer.
//!
//! An expression is S-expression text (`spec/format.md`, Expressions).
//! [`parse`] reads it into an [`Expr`], reporting read's problems at term
//! paths: `syntax`, `arity`, `reserved_name`, and `bound` for a number atom
//! past the bound once reduced. [`Expr`]'s `Display` is the
//! spec's printed form, which results write and the cover rule compares.
//!
//! Nothing here knows what a name refers to, or where a relation may appear:
//! that is resolve's.

use std::fmt;

use crate::{
    path::Path,
    problem::{
        ProblemCode,
        Problems,
    },
    profile::Level,
    rational::Rat,
};

/// A value operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Op {
    /// `$add`: the sum of two or more arguments.
    Add,
    /// `$mul`: the product of two or more arguments.
    Mul,
    /// `$sub`: the difference of two.
    Sub,
    /// `$neg`: negation.
    Neg,
    /// `$ratio`: exact division.
    Ratio,
    /// `$div`: the floored quotient, by a positive divisor.
    Quot,
    /// `$mod`: the floored remainder, by a positive divisor.
    Rem,
    /// `$floor`.
    Floor,
    /// `$ceil`.
    Ceil,
    /// `$min` of two or more.
    Min,
    /// `$max` of two or more.
    Max,
    /// `$abs`.
    Abs,
    /// `$if`: a relation, then up to two branches.
    If,
    /// `$pow`: a power.
    Pow,
}

/// The number of arguments an operator takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arity {
    /// Exactly this many.
    Exactly(usize),
    /// This many or more.
    AtLeast(usize),
    /// Between the two, inclusive.
    Between(usize, usize),
}

impl Arity {
    /// Whether `n` arguments fit.
    pub fn admits(
        self,
        n: usize,
    ) -> bool {
        match self {
            Arity::Exactly(k) => n == k,
            Arity::AtLeast(k) => n >= k,
            Arity::Between(lo, hi) => (lo..=hi).contains(&n),
        }
    }
}

impl Op {
    /// Every operator.
    pub const ALL: [Op; 14] = [
        Op::Add,
        Op::Mul,
        Op::Sub,
        Op::Neg,
        Op::Ratio,
        Op::Quot,
        Op::Rem,
        Op::Floor,
        Op::Ceil,
        Op::Min,
        Op::Max,
        Op::Abs,
        Op::If,
        Op::Pow,
    ];

    /// The operator's spelling.
    pub fn word(self) -> &'static str {
        match self {
            Op::Add => "$add",
            Op::Mul => "$mul",
            Op::Sub => "$sub",
            Op::Neg => "$neg",
            Op::Ratio => "$ratio",
            Op::Quot => "$div",
            Op::Rem => "$mod",
            Op::Floor => "$floor",
            Op::Ceil => "$ceil",
            Op::Min => "$min",
            Op::Max => "$max",
            Op::Abs => "$abs",
            Op::If => "$if",
            Op::Pow => "$pow",
        }
    }

    /// The operator spelled `word`, if any.
    pub fn parse(word: &str) -> Option<Op> {
        Op::ALL.into_iter().find(|op| op.word() == word)
    }

    /// The number of arguments it takes.
    pub fn arity(self) -> Arity {
        match self {
            Op::Add | Op::Mul | Op::Min | Op::Max => Arity::AtLeast(2),
            Op::Sub | Op::Ratio | Op::Quot | Op::Rem | Op::Pow => Arity::Exactly(2),
            Op::Neg | Op::Floor | Op::Ceil | Op::Abs => Arity::Exactly(1),
            Op::If => Arity::Between(1, 3),
        }
    }

    /// The level that introduces it: the level from which the determination
    /// may invert, open or split a term that applies it. Every level
    /// evaluates it forward.
    pub fn level(self) -> Level {
        match self {
            Op::Add | Op::Mul | Op::Sub | Op::Neg | Op::Ratio => Level::L0,
            Op::Quot | Op::Rem | Op::Floor | Op::Ceil => Level::L3,
            Op::Min | Op::Max | Op::Abs | Op::If => Level::L4,
            Op::Pow => Level::L5,
        }
    }
}

/// A relation between two expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Rel {
    /// `$eq`.
    Eq,
    /// `$lt`.
    Lt,
    /// `$le`.
    Le,
    /// `$gt`.
    Gt,
    /// `$ge`.
    Ge,
    /// `$ne`.
    Ne,
}

impl Rel {
    /// Every relation.
    pub const ALL: [Rel; 6] = [Rel::Eq, Rel::Lt, Rel::Le, Rel::Gt, Rel::Ge, Rel::Ne];

    /// The relation's spelling.
    pub fn word(self) -> &'static str {
        match self {
            Rel::Eq => "$eq",
            Rel::Lt => "$lt",
            Rel::Le => "$le",
            Rel::Gt => "$gt",
            Rel::Ge => "$ge",
            Rel::Ne => "$ne",
        }
    }

    /// The relation spelled `word`, if any.
    pub fn parse(word: &str) -> Option<Rel> {
        Rel::ALL.into_iter().find(|r| r.word() == word)
    }

    /// The level that introduces it: the level from which the determination
    /// may invert, open or split a term that applies it. Every level
    /// evaluates it forward.
    pub fn level(self) -> Level {
        match self {
            Rel::Eq => Level::L0,
            _ => Level::L4,
        }
    }

    /// Its negation: `$eq` and `$ne`, `$lt` and `$ge`, and `$gt` and `$le`
    /// swap.
    ///
    /// ```
    /// use dimsolve::sexp::Rel;
    ///
    /// assert_eq!(Rel::Lt.negated(), Rel::Ge);
    /// assert_eq!(Rel::Ge.negated(), Rel::Lt);
    /// ```
    pub fn negated(self) -> Rel {
        match self {
            Rel::Eq => Rel::Ne,
            Rel::Ne => Rel::Eq,
            Rel::Lt => Rel::Ge,
            Rel::Ge => Rel::Lt,
            Rel::Gt => Rel::Le,
            Rel::Le => Rel::Gt,
        }
    }

    /// Whether it holds between two values.
    pub fn holds(
        self,
        a: &Rat,
        b: &Rat,
    ) -> bool {
        match self {
            Rel::Eq => a == b,
            Rel::Ne => a != b,
            Rel::Lt => a < b,
            Rel::Le => a <= b,
            Rel::Gt => a > b,
            Rel::Ge => a >= b,
        }
    }
}

/// An expression as written, read but not resolved.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    /// A number.
    Num(Rat),
    /// A name, not yet resolved.
    Name(String),
    /// An operator applied to its arguments.
    Op(Op, Vec<Expr>),
    /// A relation between two expressions.
    Rel(Rel, Box<Expr>, Box<Expr>),
}

impl fmt::Display for Expr {
    /// The printed form: tokens separated by one space, none after `(` or
    /// before `)`, numbers reduced.
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        match self {
            Expr::Num(n) => write!(f, "{n}"),
            Expr::Name(n) => f.write_str(n),
            Expr::Op(op, args) => {
                write!(f, "({}", op.word())?;
                for a in args {
                    write!(f, " {a}")?;
                }
                f.write_str(")")
            }
            Expr::Rel(rel, a, b) => write!(f, "({} {a} {b})", rel.word()),
        }
    }
}

/// Whether `text` is a `name`, lowercase `snake_case`:
/// `[a-z] [a-z0-9]* ('_' [a-z0-9]+)*`.
///
/// ```
/// use dimsolve::sexp::is_name;
///
/// assert!(is_name("h_win"));
/// assert!(is_name("x1"));
/// assert!(!is_name("1x"));
/// assert!(!is_name("$1"));
/// assert!(!is_name("Off"));
/// assert!(!is_name("_x"));
/// assert!(!is_name("x_"));
/// assert!(!is_name("a__b"));
/// ```
pub fn is_name(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_lowercase())
        && text.split('_').all(|word| {
            !word.is_empty()
                && word
                    .chars()
                    .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit())
        })
}

/// Whether `text` is a reserved word: a Python keyword, hard or soft, or a
/// word that a YAML reader may read as something other than a string
/// (`spec/format.md`, Reserved names).
///
/// A token starting with `$` is not a `name` at all ([`is_name`]), so it is
/// `syntax` wherever a name is read, in an expression or in a name position.
/// An operator is `$` and a word, so its word is free as a name: `max` is a
/// name, and `$max` the operator. `if` is reserved as a Python keyword.
///
/// ```
/// use dimsolve::sexp::is_reserved;
///
/// assert!(is_reserved("off"));
/// assert!(is_reserved("class"));
/// assert!(is_reserved("type"));
/// assert!(is_reserved("if"));
/// assert!(!is_reserved("max"));
/// assert!(!is_reserved("div"));
/// assert!(!is_reserved("n"));
/// assert!(!is_reserved("y"));
/// ```
pub fn is_reserved(text: &str) -> bool {
    const PYTHON_KEYWORDS: [&str; 35] = [
        "and", "as", "assert", "async", "await", "break", "case", "class", "continue", "def",
        "del", "elif", "else", "except", "finally", "for", "from", "global", "if", "import", "in",
        "is", "lambda", "match", "nonlocal", "not", "or", "pass", "raise", "return", "try", "type",
        "while", "with", "yield",
    ];
    const YAML_WORDS: [&str; 7] = ["true", "false", "null", "yes", "no", "on", "off"];
    PYTHON_KEYWORDS.contains(&text) || YAML_WORDS.contains(&text)
}

/// A token tree: atoms and balanced lists.
enum Raw<'a> {
    Atom(&'a str),
    List(Vec<Raw<'a>>),
}

/// Reads S-expression text into an expression, with its problems reported at
/// term paths under `path`.
///
/// # Errors
///
/// The problems, when there are any: `syntax` at `path` for text that is not
/// one S-expression, or at a term path for a list whose first item is not an
/// operator or a relation, or for a token after the first that is neither a
/// number nor a name, such as an operator or any other `$` token; `arity` at a
/// list's term path; `reserved_name` at an argument's term path. Every term is
/// checked, the arguments of a list with a problem of its own among them,
/// except inside a list whose first item is a list. A term path's steps are
/// `.op[i]`, with `op` the list's first token as written.
///
/// ```
/// use dimsolve::{
///     path::Path,
///     sexp::parse,
/// };
///
/// let at = Path::contract().key("rules").key("e");
/// let e = parse("($add ($mul h_win  tile) 6/4)", &at).unwrap();
/// assert_eq!(e.to_string(), "($add ($mul h_win tile) 3/2)");
///
/// let problems = parse("($add h true $x)", &at).unwrap_err();
/// let found: Vec<String> = problems
///     .iter()
///     .map(|p| format!("{} {}", p.at, p.code))
///     .collect();
/// assert_eq!(
///     found,
///     ["rules.e.$add[1] reserved_name", "rules.e.$add[2] syntax"]
/// );
/// ```
pub fn parse(
    text: &str,
    path: &Path,
) -> Result<Expr, Problems> {
    let mut problems = Problems::default();
    let Some(raw) = structure(text) else {
        problems.add(path.clone(), ProblemCode::Syntax);
        return Err(problems);
    };
    let expr = convert(&raw, path, &mut problems);
    match expr {
        Some(e) if problems.is_empty() => Ok(e),
        _ => Err(problems),
    }
}

/// Splits text into tokens, and the tokens into exactly one balanced tree;
/// `None` when it is not one.
fn structure(text: &str) -> Option<Raw<'_>> {
    let mut stack: Vec<Vec<Raw<'_>>> = vec![Vec::new()];
    let mut rest = text;
    loop {
        rest = rest.trim_start();
        let Some(c) = rest.chars().next() else { break };
        match c {
            '(' => {
                stack.push(Vec::new());
                rest = &rest[1..];
            }
            ')' => {
                let items = stack.pop()?;
                stack.last_mut()?.push(Raw::List(items));
                rest = &rest[1..];
            }
            _ => {
                let end = rest
                    .find(|c: char| c.is_whitespace() || c == '(' || c == ')')
                    .unwrap_or(rest.len());
                stack.last_mut()?.push(Raw::Atom(&rest[..end]));
                rest = &rest[end..];
            }
        }
    }
    let mut top = stack.pop()?;
    if !stack.is_empty() || top.len() != 1 {
        return None;
    }
    top.pop()
}

fn convert(
    raw: &Raw<'_>,
    path: &Path,
    problems: &mut Problems,
) -> Option<Expr> {
    match raw {
        Raw::Atom(token) => atom(token, path, problems),
        Raw::List(items) => {
            // The head, when it is an operator or a relation with the right
            // number of arguments. Every argument is checked either way, at
            // a step named by the first token as written, unless the first
            // item is itself a list: then nothing inside the list is.
            let args = items.get(1..).unwrap_or_default();
            let word = match items.first() {
                Some(Raw::Atom(word)) => *word,
                _ => {
                    problems.add(path.clone(), ProblemCode::Syntax);
                    return None;
                }
            };
            let head = Op::parse(word)
                .map(Ok)
                .or_else(|| Rel::parse(word).map(Err));
            let head = match head {
                None => {
                    problems.add(path.clone(), ProblemCode::Syntax);
                    None
                }
                Some(head) => {
                    let arity = match head {
                        Ok(op) => op.arity(),
                        Err(_) => Arity::Exactly(2),
                    };
                    if arity.admits(args.len()) {
                        Some(head)
                    } else {
                        problems.add(path.clone(), ProblemCode::Arity);
                        None
                    }
                }
            };
            let args: Vec<Option<Expr>> = args
                .iter()
                .enumerate()
                .map(|(i, a)| convert(a, &path.step(word, i), problems))
                .collect();
            let head = head?;
            let args: Vec<Expr> = args.into_iter().collect::<Option<_>>()?;
            Some(match head {
                Ok(op) => Expr::Op(op, args),
                Err(rel) => {
                    let [a, b]: [Expr; 2] = args.try_into().ok()?;
                    Expr::Rel(rel, Box::new(a), Box::new(b))
                }
            })
        }
    }
}

fn atom(
    token: &str,
    path: &Path,
    problems: &mut Problems,
) -> Option<Expr> {
    if let Ok(n) = token.parse::<Rat>() {
        if n.is_bounded() {
            Some(Expr::Num(n))
        } else {
            problems.add(path.clone(), ProblemCode::Bound);
            None
        }
    } else if is_name(token) {
        if is_reserved(token) {
            problems.add(path.clone(), ProblemCode::ReservedName);
            None
        } else {
            Some(Expr::Name(token.to_string()))
        }
    } else {
        problems.add(path.clone(), ProblemCode::Syntax);
        None
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn problems_of(text: &str) -> Vec<String> {
        match parse(text, &Path::contract().key("e")) {
            Ok(_) => vec![],
            Err(ps) => ps.iter().map(|p| format!("{} {}", p.at, p.code)).collect(),
        }
    }

    #[test]
    fn read_problems() {
        assert_eq!(problems_of("($add h"), ["e syntax"]);
        assert_eq!(problems_of("a b"), ["e syntax"]);
        assert_eq!(problems_of(""), ["e syntax"]);
        assert_eq!(problems_of(")"), ["e syntax"]);
        assert_eq!(problems_of("()"), ["e syntax"]);
        assert_eq!(problems_of("(h 1 2)"), ["e syntax"]);
        assert_eq!(problems_of("(($add 1 2) 3)"), ["e syntax"]);
        assert_eq!(problems_of("($add h w $x)"), ["e.$add[2] syntax"]);
        assert_eq!(problems_of("($neg h w)"), ["e arity"]);
        assert_eq!(
            problems_of("($neg h true)"),
            ["e arity", "e.$neg[1] reserved_name"]
        );
        assert_eq!(problems_of("(foo $x)"), ["e syntax", "e.foo[0] syntax"]);
        assert_eq!(
            problems_of("($add ($neg h h) true)"),
            ["e.$add[0] arity", "e.$add[1] reserved_name"]
        );
        assert_eq!(problems_of("(($neg) ($abs on))"), ["e syntax"]);
        assert_eq!(problems_of("(($add 1 2) true)"), ["e syntax"]);
        assert_eq!(
            problems_of("($x true)"),
            ["e syntax", "e.$x[0] reserved_name"]
        );
        assert_eq!(
            problems_of("($if ($gt h on) 1)"),
            ["e.$if[0].$gt[1] reserved_name"]
        );
        assert_eq!(
            problems_of("($if ($gt h 3) ($div h true) 1)"),
            ["e.$if[1].$div[1] reserved_name"]
        );
        assert_eq!(problems_of("($if)"), ["e arity"]);
        assert_eq!(problems_of("($add h true)"), ["e.$add[1] reserved_name"]);
        assert_eq!(problems_of("off"), ["e reserved_name"]);
        assert_eq!(problems_of("($add 007 1)"), ["e.$add[0] syntax"]);
        assert_eq!(problems_of("($add 1.5 1)"), ["e.$add[0] syntax"]);
        assert_eq!(
            problems_of("($add h 9007199254740992)"),
            ["e.$add[1] bound"]
        );
        assert_eq!(
            problems_of("($add h -1/9007199254740992)"),
            ["e.$add[1] bound"]
        );
        assert_eq!(problems_of("9007199254740992"), ["e bound"]);
        assert!(problems_of("($add h -9007199254740991 18014398509481982/2)").is_empty());
        assert!(problems_of("($if ($lt 1 0) ($ratio 1 0) 2)").is_empty());
        assert!(problems_of("  ($add\n h\t1)  ").is_empty());
    }

    #[test]
    fn operators_are_dollar_words_and_first_only() {
        // An operator or a relation as an argument, or any other `$` token,
        // is `syntax`; so is a first token that is neither.
        assert_eq!(problems_of("($add a $x)"), ["e.$add[1] syntax"]);
        assert_eq!(problems_of("($add a $neg)"), ["e.$add[1] syntax"]);
        assert_eq!(problems_of("($add a $lt)"), ["e.$add[1] syntax"]);
        assert_eq!(problems_of("$add"), ["e syntax"]);
        assert_eq!(problems_of("($foo a)"), ["e syntax"]);
        assert_eq!(problems_of("(add a b)"), ["e syntax"]);
        assert_eq!(problems_of("(+ a b)"), ["e syntax"]);
        assert_eq!(problems_of("(< a b)"), ["e syntax"]);
        // The operator words are names; `if` is a Python keyword.
        assert!(problems_of("($max max div)").is_empty());
        assert!(problems_of("($div div mod)").is_empty());
        assert_eq!(problems_of("($add if 1)"), ["e.$add[0] reserved_name"]);
        assert_eq!(problems_of("if"), ["e reserved_name"]);
        assert_eq!(
            parse("($max max 1)", &Path::contract()),
            Ok(Expr::Op(
                Op::Max,
                vec![Expr::Name("max".to_string()), Expr::Num(Rat::from(1))]
            ))
        );
    }

    #[test]
    fn printing_normalizes_space_and_numbers() {
        let e = parse("( $lt  ($mul 2 pad)   6/4 )", &Path::contract()).unwrap();
        assert_eq!(e.to_string(), "($lt ($mul 2 pad) 3/2)");
    }

    /// A name: often an operator's word without its `$`, which is a name
    /// like any other, unless it is reserved (`if`).
    fn name() -> impl Strategy<Value = String> {
        let words: Vec<String> = Op::ALL
            .iter()
            .map(|op| op.word())
            .chain(Rel::ALL.iter().map(|r| r.word()))
            .map(|w| w.trim_start_matches('$').to_string())
            .filter(|w| !is_reserved(w))
            .collect();
        prop_oneof![
            "[a-z][a-z0-9]{0,2}(_[a-z0-9]{1,2}){0,2}"
                .prop_filter("not reserved", |n| !is_reserved(n)),
            prop::sample::select(words),
        ]
    }

    fn number() -> impl Strategy<Value = Rat> {
        (-50i64..50, 1i64..9)
            .prop_map(|(n, d)| Rat::ratio(n.into(), d.into()).expect("nonzero denominator"))
    }

    fn expr() -> impl Strategy<Value = Expr> {
        let leaf = prop_oneof![number().prop_map(Expr::Num), name().prop_map(Expr::Name)];
        leaf.prop_recursive(4, 32, 4, |inner| {
            prop_oneof![
                (prop::sample::select(Op::ALL.to_vec()), Just(inner.clone())).prop_flat_map(
                    |(op, inner)| {
                        let (lo, hi) = match op.arity() {
                            Arity::Exactly(k) => (k, k),
                            Arity::AtLeast(k) => (k, k + 2),
                            Arity::Between(lo, hi) => (lo, hi),
                        };
                        prop::collection::vec(inner, lo..=hi)
                            .prop_map(move |args| Expr::Op(op, args))
                    }
                ),
                (
                    prop::sample::select(Rel::ALL.to_vec()),
                    inner.clone(),
                    inner
                )
                    .prop_map(|(r, a, b)| Expr::Rel(r, Box::new(a), Box::new(b))),
            ]
        })
    }

    proptest! {
        #[test]
        fn parsing_a_printed_expression_gives_it_back(e in expr()) {
            let printed = e.to_string();
            prop_assert_eq!(parse(&printed, &Path::contract()), Ok(e));
        }
    }
}
