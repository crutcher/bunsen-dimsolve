//! Reading YAML by the spec's rules.
//!
//! `spec/format.md` (Reading YAML) reads case and result documents with the
//! YAML 1.2 core schema, only the core tags, integers within ±(2⁵³ − 1), and no
//! key written twice; anchors and aliases are allowed. The event parser
//! (`saphyr-parser`) gives the document's structure, and this module applies
//! those rules itself: it resolves each plain scalar by the core schema, checks
//! tags, expands aliases and refuses a duplicate key, giving a [`Node`] tree.

use std::{
    collections::HashMap,
    fmt,
};

use num_bigint::BigInt;
use num_traits::ToPrimitive;
use saphyr_parser::{
    Event,
    Parser,
    ScalarStyle,
    Tag,
};

use crate::rational::YAML_INT_LIMIT;

/// A YAML node, with its scalars resolved by the core schema.
#[derive(Clone, Debug, PartialEq)]
pub enum Node {
    /// A scalar.
    Scalar(Scalar),
    /// A sequence.
    Seq(Vec<Node>),
    /// A mapping, its entries in document order. Keys are scalars, and no two
    /// are equal.
    Map(Vec<(Scalar, Node)>),
}

/// A scalar: its text as written, and its value by the core schema.
#[derive(Clone, Debug, PartialEq)]
pub struct Scalar {
    /// The scalar's text, after YAML's quoting and escapes are undone.
    pub text: String,
    /// What the core schema reads it as.
    pub value: ScalarValue,
}

/// A scalar's value, as the YAML 1.2 core schema resolves it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScalarValue {
    /// `null`, `~` or nothing.
    Null,
    /// `true` or `false`.
    Bool(bool),
    /// An integer, decimal, octal (`0o`) or hexadecimal (`0x`), within ±(2⁵³ −
    /// 1).
    Int(i64),
    /// A floating-point number. Its value is never needed, so it is not kept.
    Float,
    /// A string.
    Str,
}

/// Why a document can't be read as YAML under the spec's rules.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum YamlError {
    /// The YAML parser refused the text.
    Syntax(String),
    /// A mapping has a key written twice.
    DuplicateKey(String),
    /// A mapping key is a sequence or a mapping.
    ComplexKey,
    /// An integer beyond ±(2⁵³ − 1).
    IntegerOutOfRange(String),
    /// A tag outside the core schema, or one that doesn't fit its node.
    Tag(String),
    /// More than one document.
    MultipleDocuments,
    /// An alias to an anchor that is not defined.
    UnknownAnchor,
}

impl fmt::Display for YamlError {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        match self {
            YamlError::Syntax(m) => write!(f, "YAML syntax: {m}"),
            YamlError::DuplicateKey(k) => write!(f, "the key `{k}` is written twice"),
            YamlError::ComplexKey => f.write_str("a key is a sequence or a mapping"),
            YamlError::IntegerOutOfRange(t) => write!(f, "the integer {t} is beyond ±(2^53 - 1)"),
            YamlError::Tag(t) => write!(f, "the tag {t} is not allowed here"),
            YamlError::MultipleDocuments => f.write_str("more than one document"),
            YamlError::UnknownAnchor => f.write_str("an alias to an unknown anchor"),
        }
    }
}

impl std::error::Error for YamlError {}

impl Node {
    /// The node's scalar, when it is one.
    pub fn as_scalar(&self) -> Option<&Scalar> {
        match self {
            Node::Scalar(s) => Some(s),
            _ => None,
        }
    }
}

impl Scalar {
    /// A string scalar.
    pub fn string(text: &str) -> Scalar {
        Scalar {
            text: text.to_string(),
            value: ScalarValue::Str,
        }
    }

    /// The scalar's text, when it is a string.
    pub fn as_str(&self) -> Option<&str> {
        (self.value == ScalarValue::Str).then_some(self.text.as_str())
    }

    /// Whether two keys are the same key: the same kind, and the same value.
    fn same_key(
        &self,
        other: &Scalar,
    ) -> bool {
        match (&self.value, &other.value) {
            (ScalarValue::Str, ScalarValue::Str) => self.text == other.text,
            (ScalarValue::Float, ScalarValue::Float) => self.text == other.text,
            (a, b) => a == b,
        }
    }
}

/// Reads a document by the spec's YAML rules.
///
/// An empty stream reads as a null scalar.
///
/// # Errors
///
/// A [`YamlError`] when the text is not YAML, or breaks one of the rules.
///
/// ```
/// use caliper_contracts::yaml::{
///     Node,
///     ScalarValue,
///     YamlError,
///     read,
/// };
///
/// let Node::Map(entries) = read("a: [017, 0o17, 0x10, off, 3/2]").unwrap()
/// else {
///     panic!()
/// };
/// let Node::Seq(items) = &entries[0].1 else {
///     panic!()
/// };
/// let values: Vec<_> = items
///     .iter()
///     .map(|n| n.as_scalar().unwrap().value.clone())
///     .collect();
/// assert_eq!(
///     values,
///     [
///         ScalarValue::Int(17),
///         ScalarValue::Int(15),
///         ScalarValue::Int(16),
///         ScalarValue::Str,
///         ScalarValue::Str,
///     ]
/// );
/// assert!(matches!(
///     read("a: 1\na: 2"),
///     Err(YamlError::DuplicateKey(_))
/// ));
/// ```
pub fn read(text: &str) -> Result<Node, YamlError> {
    let mut builder = Builder::default();
    for event in Parser::new_from_str(text) {
        let (event, _span) = event.map_err(|e| YamlError::Syntax(e.to_string()))?;
        builder.event(event)?;
    }
    Ok(builder.document.unwrap_or(Node::Scalar(Scalar {
        text: String::new(),
        value: ScalarValue::Null,
    })))
}

/// A collection being built, with its anchor.
enum Open {
    Seq(usize, Vec<Node>),
    Map(usize, Vec<(Scalar, Node)>, Option<Scalar>),
}

#[derive(Default)]
struct Builder {
    stack: Vec<Open>,
    anchors: HashMap<usize, Node>,
    document: Option<Node>,
    documents: usize,
}

impl Builder {
    fn event(
        &mut self,
        event: Event<'_>,
    ) -> Result<(), YamlError> {
        match event {
            Event::StreamStart | Event::StreamEnd | Event::DocumentEnd | Event::Nothing => Ok(()),
            Event::DocumentStart(_) => {
                self.documents += 1;
                if self.documents > 1 {
                    Err(YamlError::MultipleDocuments)
                } else {
                    Ok(())
                }
            }
            Event::Alias(id) => {
                let node = self
                    .anchors
                    .get(&id)
                    .cloned()
                    .ok_or(YamlError::UnknownAnchor)?;
                self.complete(node)
            }
            Event::Scalar(text, style, anchor, tag) => {
                let scalar = resolve_scalar(&text, style, tag.as_deref())?;
                let node = Node::Scalar(scalar);
                if anchor != 0 {
                    self.anchors.insert(anchor, node.clone());
                }
                self.complete(node)
            }
            Event::SequenceStart(anchor, tag) => {
                check_collection_tag(tag.as_deref(), "seq")?;
                self.stack.push(Open::Seq(anchor, Vec::new()));
                Ok(())
            }
            Event::MappingStart(anchor, tag) => {
                check_collection_tag(tag.as_deref(), "map")?;
                self.stack.push(Open::Map(anchor, Vec::new(), None));
                Ok(())
            }
            Event::SequenceEnd | Event::MappingEnd => {
                let (anchor, node) = match self.stack.pop() {
                    Some(Open::Seq(anchor, items)) => (anchor, Node::Seq(items)),
                    Some(Open::Map(anchor, entries, _)) => (anchor, Node::Map(entries)),
                    None => return Err(YamlError::Syntax("unbalanced collection".into())),
                };
                if anchor != 0 {
                    self.anchors.insert(anchor, node.clone());
                }
                self.complete(node)
            }
        }
    }

    fn complete(
        &mut self,
        node: Node,
    ) -> Result<(), YamlError> {
        match self.stack.last_mut() {
            None => {
                self.document = Some(node);
                Ok(())
            }
            Some(Open::Seq(_, items)) => {
                items.push(node);
                Ok(())
            }
            Some(Open::Map(_, entries, pending)) => match pending.take() {
                None => {
                    let Node::Scalar(key) = node else {
                        return Err(YamlError::ComplexKey);
                    };
                    if entries.iter().any(|(k, _)| k.same_key(&key)) {
                        return Err(YamlError::DuplicateKey(key.text));
                    }
                    *pending = Some(key);
                    Ok(())
                }
                Some(key) => {
                    entries.push((key, node));
                    Ok(())
                }
            },
        }
    }
}

const CORE: &str = "tag:yaml.org,2002:";

fn check_collection_tag(
    tag: Option<&Tag>,
    kind: &str,
) -> Result<(), YamlError> {
    match tag {
        None => Ok(()),
        Some(t) if t.handle == "!" && t.suffix.is_empty() => Ok(()),
        Some(t) if t.handle == CORE && t.suffix == kind => Ok(()),
        Some(t) => Err(YamlError::Tag(t.to_string())),
    }
}

/// Resolves a scalar by the core schema: a plain scalar by its text, a quoted
/// or block one as a string, and a tagged one by its tag.
fn resolve_scalar(
    text: &str,
    style: ScalarStyle,
    tag: Option<&Tag>,
) -> Result<Scalar, YamlError> {
    let value = match tag {
        None if style == ScalarStyle::Plain => core_value(text)?,
        None => ScalarValue::Str,
        Some(t) if t.handle == "!" && t.suffix.is_empty() => ScalarValue::Str,
        Some(t) if t.handle == CORE => {
            let wanted = match t.suffix.as_str() {
                "str" => return Ok(Scalar::string(text)),
                "null" => ScalarKind::Null,
                "bool" => ScalarKind::Bool,
                "int" => ScalarKind::Int,
                "float" => ScalarKind::Float,
                _ => return Err(YamlError::Tag(t.to_string())),
            };
            let value = core_value(text)?;
            // An integer is also a float, under `!!float`.
            let fits = match (&value, wanted) {
                (ScalarValue::Null, ScalarKind::Null)
                | (ScalarValue::Bool(_), ScalarKind::Bool)
                | (ScalarValue::Int(_), ScalarKind::Int)
                | (ScalarValue::Float, ScalarKind::Float) => true,
                (ScalarValue::Int(_), ScalarKind::Float) => {
                    return Ok(Scalar {
                        text: text.to_string(),
                        value: ScalarValue::Float,
                    });
                }
                _ => false,
            };
            if !fits {
                return Err(YamlError::Tag(t.to_string()));
            }
            value
        }
        Some(t) => return Err(YamlError::Tag(t.to_string())),
    };
    Ok(Scalar {
        text: text.to_string(),
        value,
    })
}

#[derive(Clone, Copy)]
enum ScalarKind {
    Null,
    Bool,
    Int,
    Float,
}

/// The YAML 1.2 core schema's reading of a plain scalar.
fn core_value(text: &str) -> Result<ScalarValue, YamlError> {
    match text {
        "" | "~" | "null" | "Null" | "NULL" => return Ok(ScalarValue::Null),
        "true" | "True" | "TRUE" => return Ok(ScalarValue::Bool(true)),
        "false" | "False" | "FALSE" => return Ok(ScalarValue::Bool(false)),
        _ => {}
    }
    let int = if let Some(octal) = text.strip_prefix("0o") {
        digits(octal, 8).then(|| BigInt::parse_bytes(octal.as_bytes(), 8))
    } else if let Some(hex) = text.strip_prefix("0x") {
        digits(hex, 16).then(|| BigInt::parse_bytes(hex.as_bytes(), 16))
    } else {
        let body = text.strip_prefix(['-', '+']).unwrap_or(text);
        digits(body, 10).then(|| {
            BigInt::parse_bytes(body.as_bytes(), 10)
                .map(|n| if text.starts_with('-') { -n } else { n })
        })
    };
    if let Some(n) = int {
        let n = n.ok_or_else(|| YamlError::IntegerOutOfRange(text.to_string()))?;
        return match n.to_i64() {
            Some(v) if v.abs() <= YAML_INT_LIMIT => Ok(ScalarValue::Int(v)),
            _ => Err(YamlError::IntegerOutOfRange(text.to_string())),
        };
    }
    if is_float(text) {
        return Ok(ScalarValue::Float);
    }
    Ok(ScalarValue::Str)
}

fn digits(
    text: &str,
    radix: u32,
) -> bool {
    !text.is_empty() && text.chars().all(|c| c.is_digit(radix))
}

/// The core schema's float:
/// `[-+]?(\.[0-9]+|[0-9]+(\.[0-9]*)?)([eE][-+]?[0-9]+)?`, the infinities and
/// NaN.
fn is_float(text: &str) -> bool {
    if matches!(text, ".nan" | ".NaN" | ".NAN") {
        return true;
    }
    let body = text.strip_prefix(['-', '+']).unwrap_or(text);
    if matches!(body, ".inf" | ".Inf" | ".INF") {
        return true;
    }
    let (mantissa, exponent) = match body.find(['e', 'E']) {
        Some(i) => (&body[..i], Some(&body[i + 1..])),
        None => (body, None),
    };
    let mantissa_ok = match mantissa.split_once('.') {
        Some(("", frac)) => digits(frac, 10),
        Some((whole, frac)) => digits(whole, 10) && frac.chars().all(|c| c.is_ascii_digit()),
        None => digits(mantissa, 10),
    };
    let exponent_ok = exponent.is_none_or(|e| digits(e.strip_prefix(['-', '+']).unwrap_or(e), 10));
    mantissa_ok && exponent_ok
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scalar(text: &str) -> Result<ScalarValue, YamlError> {
        match read(text)? {
            Node::Scalar(s) => Ok(s.value),
            other => panic!("not a scalar: {other:?}"),
        }
    }

    #[test]
    fn the_core_schema() {
        use ScalarValue::*;
        for (text, value) in [
            ("017", Int(17)),
            ("0o17", Int(15)),
            ("0x10", Int(16)),
            ("-3", Int(-3)),
            ("+3", Int(3)),
            ("9007199254740991", Int(9007199254740991)),
            ("1.5", Float),
            ("1e3", Float),
            (".5", Float),
            ("-.inf", Float),
            (".nan", Float),
            ("true", Bool(true)),
            ("False", Bool(false)),
            ("~", Null),
            ("null", Null),
            ("off", Str),
            ("yes", Str),
            ("3/2", Str),
            ("-0o17", Str),
            ("'10'", Str),
            ("\"true\"", Str),
            ("!!str 10", Str),
            ("!!int 10", Int(10)),
            ("!!float 10", Float),
        ] {
            assert_eq!(scalar(text), Ok(value), "{text}");
        }
    }

    #[test]
    fn integers_beyond_the_limit_are_refused() {
        assert!(matches!(
            scalar("9007199254740992"),
            Err(YamlError::IntegerOutOfRange(_))
        ));
        assert!(matches!(
            scalar("-9007199254740992"),
            Err(YamlError::IntegerOutOfRange(_))
        ));
        assert_eq!(scalar("\"9007199254740992\""), Ok(ScalarValue::Str));
    }

    #[test]
    fn tags_outside_the_core_schema_are_refused() {
        assert!(matches!(read("!foo 1"), Err(YamlError::Tag(_))));
        assert!(matches!(read("!!int abc"), Err(YamlError::Tag(_))));
        assert!(matches!(read("!!set {a: 1}"), Err(YamlError::Tag(_))));
        assert!(read("!!map {a: 1}").is_ok());
    }

    #[test]
    fn duplicate_keys_compare_by_value() {
        assert!(matches!(
            read("{a: 1, a: 2}"),
            Err(YamlError::DuplicateKey(_))
        ));
        assert!(matches!(
            read("{1: a, 01: b}"),
            Err(YamlError::DuplicateKey(_))
        ));
        assert!(read("{1: a, '1': b}").is_ok());
    }

    #[test]
    fn aliases_expand() {
        let node = read("a: &x [1, 2]\nb: *x").unwrap();
        let Node::Map(entries) = node else { panic!() };
        assert_eq!(entries[0].1, entries[1].1);
    }

    #[test]
    fn complex_keys_and_streams_are_refused() {
        assert_eq!(read("? [a]\n: 1"), Err(YamlError::ComplexKey));
        assert_eq!(read("a\n---\nb"), Err(YamlError::MultipleDocuments));
        assert!(matches!(read("[a"), Err(YamlError::Syntax(_))));
    }

    #[test]
    fn an_empty_stream_is_null() {
        assert_eq!(scalar(""), Ok(ScalarValue::Null));
    }
}
