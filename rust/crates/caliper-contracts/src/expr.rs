//! Expressions as written: operators, relations, and the expression tree.
//!
//! An expression is YAML (`spec/format.md`, Expressions): an atom is a scalar,
//! a number or a name, and a term is a list whose first item is its operator
//! or relation, as `[$add, [$mul, h_win, tile], 2]`. [`read`] reads an
//! expression position into an [`Expr`], reporting read's problems at term
//! paths: `syntax`, `arity`, `reserved_name`, `wrong_kind`, and `bound` for a
//! number atom past the bound once reduced. [`Expr`]'s `Display` is the
//! expression's one written form (`spec/format.md`, Writing an expression),
//! a YAML flow list, which messages and the cover rule use.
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
    yaml::{
        Node,
        Scalar,
        ScalarValue,
    },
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
    /// use caliper_contracts::expr::Rel;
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

impl Expr {
    /// Every name atom of the expression, anywhere in it, in written order,
    /// with repeats.
    ///
    /// ```
    /// use caliper_contracts::expr::{
    ///     Expr,
    ///     Op,
    /// };
    ///
    /// let e = Expr::Op(
    ///     Op::Mul,
    ///     vec![
    ///         Expr::Name("gh".into()),
    ///         Expr::Num(2.into()),
    ///         Expr::Name("gw".into()),
    ///     ],
    /// );
    /// assert_eq!(e.names(), ["gh", "gw"]);
    /// ```
    pub fn names(&self) -> Vec<&str> {
        let mut out = Vec::new();
        let mut stack = vec![self];
        while let Some(e) = stack.pop() {
            match e {
                Expr::Num(_) => {}
                Expr::Name(n) => out.push(n.as_str()),
                Expr::Op(_, args) => stack.extend(args.iter().rev()),
                Expr::Rel(_, a, b) => stack.extend([b.as_ref(), a.as_ref()]),
            }
        }
        out
    }
}

impl fmt::Display for Expr {
    /// The written form: each term a YAML flow list, its items separated by
    /// `, `, and each number reduced, written plain when it is an integer
    /// within the YAML limit and quoted otherwise, as `[$lt, [$mul, 2, pad],
    /// "3/2"]`.
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        match self {
            Expr::Num(n) => write_number(f, n),
            Expr::Name(n) => f.write_str(n),
            Expr::Op(op, args) => {
                f.write_str("[")?;
                f.write_str(op.word())?;
                for a in args {
                    write!(f, ", {a}")?;
                }
                f.write_str("]")
            }
            Expr::Rel(rel, a, b) => write!(f, "[{}, {a}, {b}]", rel.word()),
        }
    }
}

/// Writes a number as an expression writes it: plain when it is an integer
/// within the YAML limit, and otherwise quoted, so that YAML reads it as a
/// number atom in a string.
fn write_number(
    f: &mut fmt::Formatter<'_>,
    n: &Rat,
) -> fmt::Result {
    if n.to_yaml_int().is_some() {
        write!(f, "{n}")
    } else {
        write!(f, "\"{n}\"")
    }
}

/// Whether `text` is a `name`, lowercase `snake_case`:
/// `[a-z] [a-z0-9]* ('_' [a-z0-9]+)*`.
///
/// ```
/// use caliper_contracts::expr::is_name;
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
/// A string starting with `$` is not a `name` at all ([`is_name`]), so it is
/// `syntax` wherever a name is read, in an expression or in a name position.
/// An operator is `$` and a word, so its word is free as a name: `max` is a
/// name, and `$max` the operator. `if` is reserved as a Python keyword.
///
/// ```
/// use caliper_contracts::expr::is_reserved;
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

/// Reads an expression position: an atom, a YAML scalar, or a term, a YAML
/// list whose first item is its operator or relation, with its problems
/// reported at term paths under `path`.
///
/// # Errors
///
/// The problems, when there are any. At the expression's path or an
/// argument's term path: `syntax` for a string that is neither a number atom
/// nor a name, such as an operator where a value goes, or for a float;
/// `reserved_name` for a reserved word, a bool or a null; `wrong_kind` for a
/// map; `bound` for a number atom past the bound once reduced. At a list's
/// term path: `syntax` for a list that is empty or whose first item is not an
/// operator or a relation, with nothing inside it checked; `arity` for the
/// wrong number of arguments. Every argument of a term is checked, those of a
/// term with a problem of its own among them. A term path's steps are
/// `.op[i]`, with `op` the list's operator or relation.
///
/// ```
/// use caliper_contracts::{
///     expr::read,
///     path::Path,
///     yaml,
/// };
///
/// let at = Path::contract().key("rules").key("e");
/// let node = yaml::read("[$add, [$mul, h_win, tile], 6/4]").unwrap();
/// let e = read(&node, &at).unwrap();
/// assert_eq!(e.to_string(), r#"[$add, [$mul, h_win, tile], "3/2"]"#);
///
/// let node = yaml::read("[$add, h, true, $x, [foo, $y]]").unwrap();
/// let problems = read(&node, &at).unwrap_err();
/// let found: Vec<String> = problems
///     .iter()
///     .map(|p| format!("{} {}", p.at, p.code))
///     .collect();
/// assert_eq!(
///     found,
///     [
///         "rules.e.$add[1] reserved_name",
///         "rules.e.$add[2] syntax",
///         "rules.e.$add[3] syntax",
///     ]
/// );
/// ```
pub fn read(
    node: &Node,
    path: &Path,
) -> Result<Expr, Problems> {
    let mut problems = Problems::default();
    match read_into(node, path, &mut problems) {
        Some(e) if problems.is_empty() => Ok(e),
        _ => Err(problems),
    }
}

fn read_into(
    node: &Node,
    path: &Path,
    problems: &mut Problems,
) -> Option<Expr> {
    let problem = |problems: &mut Problems, code| {
        problems.add(path.clone(), code);
        None
    };
    match node {
        Node::Scalar(s) => match s.value {
            ScalarValue::Str => atom(&s.text, path, problems),
            ScalarValue::Int(i) => Some(Expr::Num(Rat::from(i))),
            ScalarValue::Bool(_) | ScalarValue::Null => {
                problem(problems, ProblemCode::ReservedName)
            }
            ScalarValue::Float => problem(problems, ProblemCode::Syntax),
        },
        Node::Map(_) => problem(problems, ProblemCode::WrongKind),
        Node::Seq(items) => {
            // The head must be an operator or a relation; otherwise nothing
            // inside the list is checked. Every argument is checked, whether
            // or not the arity is right.
            let head = items
                .first()
                .and_then(Node::as_scalar)
                .and_then(Scalar::as_str)
                .and_then(|word| {
                    Op::parse(word)
                        .map(Ok)
                        .or_else(|| Rel::parse(word).map(Err))
                });
            let Some(head) = head else {
                return problem(problems, ProblemCode::Syntax);
            };
            let (word, arity) = match head {
                Ok(op) => (op.word(), op.arity()),
                Err(rel) => (rel.word(), Arity::Exactly(2)),
            };
            let args = &items[1..];
            let fits = arity.admits(args.len());
            if !fits {
                problems.add(path.clone(), ProblemCode::Arity);
            }
            let args: Vec<Option<Expr>> = args
                .iter()
                .enumerate()
                .map(|(i, a)| read_into(a, &path.step(word, i), problems))
                .collect();
            if !fits {
                return None;
            }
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

/// A string atom: a number atom, or a name.
fn atom(
    text: &str,
    path: &Path,
    problems: &mut Problems,
) -> Option<Expr> {
    if let Ok(n) = text.parse::<Rat>() {
        if n.is_bounded() {
            Some(Expr::Num(n))
        } else {
            problems.add(path.clone(), ProblemCode::Bound);
            None
        }
    } else if is_name(text) {
        if is_reserved(text) {
            problems.add(path.clone(), ProblemCode::ReservedName);
            None
        } else {
            Some(Expr::Name(text.to_string()))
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
    use crate::yaml;

    fn read_text(text: &str) -> Result<Expr, Problems> {
        let node = yaml::read(text).unwrap_or_else(|e| panic!("{e}: {text}"));
        read(&node, &Path::contract().key("e"))
    }

    fn problems_of(text: &str) -> Vec<String> {
        match read_text(text) {
            Ok(_) => vec![],
            Err(ps) => ps.iter().map(|p| format!("{} {}", p.at, p.code)).collect(),
        }
    }

    #[test]
    fn a_list_headed_by_no_operator_is_syntax_with_nothing_inside_checked() {
        assert_eq!(problems_of("[foo, $x]"), ["e syntax"]);
        assert_eq!(problems_of("[]"), ["e syntax"]);
        assert_eq!(problems_of("[[$neg, a], b]"), ["e syntax"]);
        assert_eq!(problems_of("[[$neg], [$abs, on]]"), ["e syntax"]);
        assert_eq!(problems_of("[$foo, a]"), ["e syntax"]);
        assert_eq!(problems_of("[$foo, true, {b: 1}]"), ["e syntax"]);
        assert_eq!(problems_of("[add, a, b]"), ["e syntax"]);
        assert_eq!(problems_of("[1, a, b]"), ["e syntax"]);
        assert_eq!(problems_of("[true, a]"), ["e syntax"]);
        assert_eq!(problems_of("[{$add: 1}, a]"), ["e syntax"]);
        assert_eq!(problems_of("[\"+\", a, b]"), ["e syntax"]);
        assert_eq!(
            problems_of("[$add, [foo, $x], true]"),
            ["e.$add[0] syntax", "e.$add[1] reserved_name"]
        );
    }

    #[test]
    fn s_expression_text_is_syntax() {
        assert_eq!(problems_of("\"($add a b)\""), ["e syntax"]);
        assert_eq!(problems_of("\"a b\""), ["e syntax"]);
        assert_eq!(problems_of("\"\""), ["e syntax"]);
        assert_eq!(problems_of("[$add, a, \"($neg b)\"]"), ["e.$add[1] syntax"]);
    }

    #[test]
    fn each_argument_is_an_expression_position() {
        assert_eq!(problems_of("[$add, a, {b: 1}]"), ["e.$add[1] wrong_kind"]);
        assert_eq!(problems_of("[$add, a, 1.5]"), ["e.$add[1] syntax"]);
        assert_eq!(problems_of("[$add, a, true]"), ["e.$add[1] reserved_name"]);
        assert_eq!(problems_of("[$add, a, ~]"), ["e.$add[1] reserved_name"]);
        assert_eq!(problems_of("[$add, a, null]"), ["e.$add[1] reserved_name"]);
        assert_eq!(
            problems_of("[$add, {b: 1}, 1.5, \"($add a b)\"]"),
            [
                "e.$add[0] wrong_kind",
                "e.$add[1] syntax",
                "e.$add[2] syntax"
            ]
        );
        assert_eq!(problems_of("{b: 1}"), ["e wrong_kind"]);
        assert_eq!(problems_of("1.5"), ["e syntax"]);
        assert_eq!(problems_of("true"), ["e reserved_name"]);
        assert_eq!(problems_of("~"), ["e reserved_name"]);
    }

    #[test]
    fn read_problems() {
        assert_eq!(problems_of("[$neg, h, w]"), ["e arity"]);
        assert_eq!(
            problems_of("[$neg, h, true]"),
            ["e arity", "e.$neg[1] reserved_name"]
        );
        assert_eq!(
            problems_of("[$neg, a, off]"),
            ["e arity", "e.$neg[1] reserved_name"]
        );
        assert_eq!(
            problems_of("[$add, [$neg, h, h], true]"),
            ["e.$add[0] arity", "e.$add[1] reserved_name"]
        );
        assert_eq!(
            problems_of("[$if, [$gt, h, on], 1]"),
            ["e.$if[0].$gt[1] reserved_name"]
        );
        assert_eq!(
            problems_of("[$if, [$gt, h, 3], [$div, h, true], 1]"),
            ["e.$if[1].$div[1] reserved_name"]
        );
        assert_eq!(problems_of("[$if]"), ["e arity"]);
        assert_eq!(problems_of("[$eq, a]"), ["e arity"]);
        assert_eq!(problems_of("off"), ["e reserved_name"]);
        assert_eq!(problems_of("[$add, \"007\", 1]"), ["e.$add[0] syntax"]);
        assert_eq!(problems_of("[$add, 007, 1]"), Vec::<String>::new());
        assert_eq!(
            problems_of("[$add, h, \"9007199254740992\"]"),
            ["e.$add[1] bound"]
        );
        assert_eq!(
            problems_of("[$add, h, -1/9007199254740992]"),
            ["e.$add[1] bound"]
        );
        assert_eq!(problems_of("\"9007199254740992\""), ["e bound"]);
        assert!(problems_of("[$add, h, -9007199254740991, 18014398509481982/2]").is_empty());
        assert!(problems_of("[$if, [$lt, 1, 0], [$ratio, 1, 0], 2]").is_empty());
        assert!(problems_of("[$add,\n h,\t1]").is_empty());
        assert!(problems_of("[\"$add\", h, \"3/2\"]").is_empty());
    }

    #[test]
    fn operators_are_dollar_words_and_first_only() {
        // An operator or a relation as an argument, or any other `$` string,
        // is `syntax`.
        assert_eq!(problems_of("[$add, a, $x]"), ["e.$add[1] syntax"]);
        assert_eq!(problems_of("[$add, a, $neg]"), ["e.$add[1] syntax"]);
        assert_eq!(problems_of("[$add, a, $lt]"), ["e.$add[1] syntax"]);
        assert_eq!(problems_of("$add"), ["e syntax"]);
        // The operator words are names; `if` is a Python keyword.
        assert!(problems_of("[$max, max, div]").is_empty());
        assert!(problems_of("[$div, div, mod]").is_empty());
        assert_eq!(problems_of("[$add, if, 1]"), ["e.$add[0] reserved_name"]);
        assert_eq!(problems_of("if"), ["e reserved_name"]);
        assert_eq!(
            read_text("[$max, max, 1]"),
            Ok(Expr::Op(
                Op::Max,
                vec![Expr::Name("max".to_string()), Expr::Num(Rat::from(1))]
            ))
        );
        assert_eq!(
            read_text("[$lt, a, \"3/2\"]"),
            Ok(Expr::Rel(
                Rel::Lt,
                Box::new(Expr::Name("a".to_string())),
                Box::new(Expr::Num("3/2".parse().unwrap()))
            ))
        );
    }

    #[test]
    fn writing_is_one_form() {
        let e = read_text("[ $lt ,  [$mul, 2, pad],   6/4 ]").unwrap();
        assert_eq!(e.to_string(), r#"[$lt, [$mul, 2, pad], "3/2"]"#);
        let e = read_text("[$add, \"-7\", 0x10]").unwrap();
        assert_eq!(e.to_string(), "[$add, -7, 16]");
    }

    #[test]
    fn names_are_every_atom_in_written_order() {
        let e = read_text("[$if, [$lt, h, 2], [$mul, h, w], [$add, 1, k]]").unwrap();
        assert_eq!(e.names(), ["h", "h", "w", "k"]);
        assert!(read_text("\"3/2\"").unwrap().names().is_empty());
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
        fn reading_a_written_expression_gives_it_back(e in expr()) {
            let written = e.to_string();
            prop_assert_eq!(read_text(&written), Ok(e));
        }

        /// An expression's names are the names of its written form, in order.
        #[test]
        fn names_are_the_written_names(e in expr()) {
            let written = e.to_string();
            let tokens: Vec<&str> = written
                .split(['[', ']', ',', ' '])
                .filter(|t| is_name(t))
                .collect();
            prop_assert_eq!(e.names(), tokens);
        }

        /// A result writes an expression as a YAML value that reads back as
        /// the expression.
        #[test]
        fn a_result_writes_an_expression_that_reads_back(e in expr()) {
            let doc = crate::doc::Doc::List(vec![crate::doc::Doc::expr(&e)]);
            let text = doc.to_yaml();
            let node = yaml::read(&text).unwrap_or_else(|err| panic!("{err}: {text}"));
            let Node::Seq(items) = node else {
                panic!("not a list: {text}");
            };
            prop_assert_eq!(read(&items[0], &Path::contract()), Ok(e));
        }
    }
}
