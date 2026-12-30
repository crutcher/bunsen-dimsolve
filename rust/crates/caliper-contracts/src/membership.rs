//! Memberships: a class and a range in it.
//!
//! A [`Membership`] is what a parameter, a variable, a sym, a dim position or
//! an operator's operand must be in (`spec/format.md`, Membership): a
//! [`Domain`], optional bounds, the [`Excluded`] values, and, for integers, a
//! residue class. Resolve builds one from its keys as written, with
//! [`Membership::resolve`], which expands a named class and reports
//! `membership_form`. A `for_some` variable's membership may also say whether
//! the variable is [`Witness::Public`] or [`Witness::Internal`].

use std::fmt;

use num_bigint::BigInt;
use num_traits::{
    One,
    Signed,
    Zero,
};

use crate::{
    case::{
        ExcludedDecl,
        Located,
        MembershipDecl,
    },
    path::Path,
    problem::{
        ProblemCode,
        Problems,
    },
    rational::Rat,
};

/// Whether a `for_some` variable's value is given back to the caller
/// (`spec/format.md`, Membership, `witness`).
///
/// A public variable's value is in every accepted invocation's witness; an
/// internal variable's never is, even by name. Where a variable's entry
/// doesn't say, a variable named in a dim of `accepts` or `yields` is public,
/// and any other is internal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Witness {
    /// In the witness.
    Public,
    /// Never in the witness.
    Internal,
}

impl Witness {
    /// The word for the state, as written in a case.
    ///
    /// ```
    /// use caliper_contracts::membership::Witness;
    ///
    /// assert_eq!(Witness::Internal.word(), "internal");
    /// ```
    pub fn word(self) -> &'static str {
        match self {
            Witness::Public => "public",
            Witness::Internal => "internal",
        }
    }

    /// The state a word names, when it names one.
    ///
    /// ```
    /// use caliper_contracts::membership::Witness;
    ///
    /// assert_eq!(Witness::parse("public"), Some(Witness::Public));
    /// assert_eq!(Witness::parse("hidden"), None);
    /// ```
    pub fn parse(word: &str) -> Option<Witness> {
        [Witness::Public, Witness::Internal]
            .into_iter()
            .find(|w| w.word() == word)
    }
}

impl fmt::Display for Witness {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        f.write_str(self.word())
    }
}

/// A membership's class.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Domain {
    /// The integers, ℤ.
    Int,
    /// The rationals, ℚ.
    Rat,
}

impl Domain {
    /// The domain's word.
    pub fn word(self) -> &'static str {
        match self {
            Domain::Int => "int",
            Domain::Rat => "rat",
        }
    }
}

/// A bound: a value, and whether the bound excludes it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Bound {
    /// The bound's value.
    pub value: Rat,
    /// Whether the value itself is excluded: `gt` or `lt`, not `ge` or `le`.
    pub strict: bool,
}

/// A residue class: the integers `rem + modulus·k`.
///
/// ```
/// use caliper_contracts::membership::Residue;
///
/// let even = Residue::new(2.into(), 0.into()).unwrap();
/// assert_eq!(even.modulus().to_string(), "2");
/// assert!(Residue::new(2.into(), 2.into()).is_none());
/// assert!(Residue::new(0.into(), 0.into()).is_none());
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Residue {
    modulus: BigInt,
    rem: BigInt,
}

impl Residue {
    /// The class `rem` modulo `modulus`; `None` unless `modulus ≥ 1` and `0 ≤
    /// rem < modulus`.
    pub fn new(
        modulus: BigInt,
        rem: BigInt,
    ) -> Option<Residue> {
        (modulus >= BigInt::one() && !rem.is_negative() && rem < modulus)
            .then_some(Residue { modulus, rem })
    }

    /// The modulus, at least 1.
    pub fn modulus(&self) -> &BigInt {
        &self.modulus
    }

    /// The remainder, in `[0, modulus)`.
    pub fn rem(&self) -> &BigInt {
        &self.rem
    }
}

/// The values a membership excludes, its `ne`: one or more, each once, in
/// increasing order. [`Excluded::new`] keeps that invariant.
///
/// ```
/// use caliper_contracts::{
///     membership::Excluded,
///     rational::Rat,
/// };
///
/// let gaps = Excluded::new(vec![Rat::from(2), Rat::from(3)]).unwrap();
/// assert!(gaps.contains(&Rat::from(3)));
/// assert!(!gaps.contains(&Rat::from(4)));
/// assert_eq!(Excluded::one(Rat::from(0)).values(), [Rat::from(0)]);
/// assert!(Excluded::new(vec![Rat::from(3), Rat::from(2)]).is_none());
/// assert!(Excluded::new(vec![]).is_none());
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Excluded(Vec<Rat>);

impl Excluded {
    /// The one value `value`.
    pub fn one(value: Rat) -> Excluded {
        Excluded(vec![value])
    }

    /// The values `values`; `None` unless there is at least one, and they are
    /// in strictly increasing order.
    pub fn new(values: Vec<Rat>) -> Option<Excluded> {
        (!values.is_empty() && values.windows(2).all(|w| w[0] < w[1])).then_some(Excluded(values))
    }

    /// The values, in increasing order.
    pub fn values(&self) -> &[Rat] {
        &self.0
    }

    /// Whether `q` is one of the values.
    pub fn contains(
        &self,
        q: &Rat,
    ) -> bool {
        self.0.binary_search(q).is_ok()
    }
}

/// A class and a range in it.
///
/// ```
/// use caliper_contracts::{
///     membership::Membership,
///     rational::Rat,
/// };
///
/// let m = Membership::int_ge_1();
/// assert!(m.contains(&Rat::from(1)));
/// assert!(!m.contains(&Rat::from(0)));
/// assert!(!m.contains(&"3/2".parse().unwrap()));
/// assert_eq!(m.to_string(), "{domain: int, ge: 1}");
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Membership {
    domain: Domain,
    lower: Option<Bound>,
    upper: Option<Bound>,
    ne: Option<Excluded>,
    residue: Option<Residue>,
}

impl Membership {
    /// A domain with no bounds.
    pub fn of(domain: Domain) -> Membership {
        Membership {
            domain,
            lower: None,
            upper: None,
            ne: None,
            residue: None,
        }
    }

    /// `int_ge_1`: the implicit membership of dims.
    pub fn int_ge_1() -> Membership {
        Membership::of(Domain::Int).with_lower(Rat::one(), false)
    }

    /// `rat_ne_0`: the divisor of `$ratio`.
    pub fn rat_ne_0() -> Membership {
        Membership::of(Domain::Rat).with_ne(Rat::zero())
    }

    /// `rat_gt_0`: the divisor of `$div` and `$mod`.
    pub fn rat_gt_0() -> Membership {
        Membership::of(Domain::Rat).with_lower(Rat::zero(), true)
    }

    /// The membership with a lower bound.
    pub fn with_lower(
        mut self,
        value: Rat,
        strict: bool,
    ) -> Membership {
        self.lower = Some(Bound { value, strict });
        self
    }

    /// The membership with an upper bound.
    pub fn with_upper(
        mut self,
        value: Rat,
        strict: bool,
    ) -> Membership {
        self.upper = Some(Bound { value, strict });
        self
    }

    /// The membership with one excluded value, in place of any it had.
    pub fn with_ne(
        self,
        value: Rat,
    ) -> Membership {
        self.with_excluded(Excluded::one(value))
    }

    /// The membership with excluded values, in place of any it had.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     membership::{
    ///         Excluded,
    ///         Membership,
    ///     },
    ///     rational::Rat,
    /// };
    ///
    /// let gaps = Excluded::new(vec![Rat::from(2), Rat::from(3)]).unwrap();
    /// let m = Membership::int_ge_1().with_excluded(gaps);
    /// assert_eq!(m.to_string(), "{domain: int, ge: 1, ne: [2, 3]}");
    /// assert!(m.contains(&Rat::from(4)) && !m.contains(&Rat::from(3)));
    /// ```
    pub fn with_excluded(
        mut self,
        values: Excluded,
    ) -> Membership {
        self.ne = Some(values);
        self
    }

    /// The membership with a residue class; the domain becomes `int`, the only
    /// one a residue class is in.
    pub fn with_residue(
        mut self,
        residue: Residue,
    ) -> Membership {
        self.domain = Domain::Int;
        self.residue = Some(residue);
        self
    }

    /// The domain.
    pub fn domain(&self) -> Domain {
        self.domain
    }

    /// The lower bound.
    pub fn lower(&self) -> Option<&Bound> {
        self.lower.as_ref()
    }

    /// The upper bound.
    pub fn upper(&self) -> Option<&Bound> {
        self.upper.as_ref()
    }

    /// The excluded values.
    pub fn ne(&self) -> Option<&Excluded> {
        self.ne.as_ref()
    }

    /// The residue class.
    pub fn residue(&self) -> Option<&Residue> {
        self.residue.as_ref()
    }

    /// Whether a value is a member.
    pub fn contains(
        &self,
        q: &Rat,
    ) -> bool {
        if self.domain == Domain::Int && !q.is_integer() {
            return false;
        }
        if let Some(b) = &self.lower
            && (q < &b.value || (b.strict && q == &b.value))
        {
            return false;
        }
        if let Some(b) = &self.upper
            && (q > &b.value || (b.strict && q == &b.value))
        {
            return false;
        }
        if self.ne.as_ref().is_some_and(|ne| ne.contains(q)) {
            return false;
        }
        if let Some(r) = &self.residue
            && !q.congruent(&r.modulus, &r.rem)
        {
            return false;
        }
        true
    }

    /// Whether this membership lies within `b`'s, key by key: the cover rule's
    /// table (`spec/stages.md`, prune). It is not complete: `{domain: int, gt:
    /// 0}` does not lie within `{domain: int, ge: 1}` by it.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     membership::{
    ///         Domain,
    ///         Membership,
    ///     },
    ///     rational::Rat,
    /// };
    ///
    /// let int_ge_1 = Membership::int_ge_1();
    /// assert!(int_ge_1.lies_within(&Membership::rat_ne_0()));
    /// assert!(int_ge_1.lies_within(&Membership::of(Domain::Int)));
    /// let int_gt_0 = Membership::of(Domain::Int).with_lower(Rat::zero(), true);
    /// assert!(!int_gt_0.lies_within(&int_ge_1));
    /// assert!(int_ge_1.lies_within(&int_gt_0));
    /// ```
    pub fn lies_within(
        &self,
        b: &Membership,
    ) -> bool {
        if b.domain == Domain::Int && self.domain != Domain::Int {
            return false;
        }
        if let Some(q) = &b.lower {
            let ok = match &self.lower {
                None => false,
                // `ge: q` needs `ge: p` or `gt: p` with p ≥ q; `gt: q` needs
                // `gt: p` with p ≥ q, or `ge: p` with p > q.
                Some(p) if q.strict && !p.strict => p.value > q.value,
                Some(p) => p.value >= q.value,
            };
            if !ok {
                return false;
            }
        }
        if let Some(q) = &b.upper {
            let ok = match &self.upper {
                None => false,
                Some(p) if q.strict && !p.strict => p.value < q.value,
                Some(p) => p.value <= q.value,
            };
            if !ok {
                return false;
            }
        }
        // `ne: q`, or `q` in its list: no member q.
        if let Some(ne) = &b.ne
            && ne.values().iter().any(|q| self.contains(q))
        {
            return false;
        }
        if let Some(r) = &b.residue {
            let ok = match &self.residue {
                None => false,
                Some(a) => {
                    use num_integer::Integer;
                    a.modulus.is_multiple_of(&r.modulus)
                        && (&a.rem - &r.rem).mod_floor(&r.modulus).is_zero()
                }
            };
            if !ok {
                return false;
            }
        }
        true
    }

    /// The membership's keys and values, in the order a result writes them:
    /// `domain`, `ge` or `gt`, `le` or `lt`, `ne`, `mod`, `rem`. `ne` is a
    /// number when it excludes one value, and a list when it excludes more.
    /// `rem` is left out when it is 0, its default.
    pub fn keys(&self) -> Vec<(&'static str, MembershipValue)> {
        let mut keys = vec![("domain", MembershipValue::Word(self.domain.word()))];
        if let Some(b) = &self.lower {
            keys.push((
                if b.strict { "gt" } else { "ge" },
                MembershipValue::Number(b.value.clone()),
            ));
        }
        if let Some(b) = &self.upper {
            keys.push((
                if b.strict { "lt" } else { "le" },
                MembershipValue::Number(b.value.clone()),
            ));
        }
        if let Some(ne) = &self.ne {
            keys.push((
                "ne",
                match ne.values() {
                    [one] => MembershipValue::Number(one.clone()),
                    more => MembershipValue::Numbers(more.to_vec()),
                },
            ));
        }
        if let Some(r) = &self.residue {
            keys.push((
                "mod",
                MembershipValue::Number(Rat::from_bigint(r.modulus.clone())),
            ));
            if !r.rem.is_zero() {
                keys.push((
                    "rem",
                    MembershipValue::Number(Rat::from_bigint(r.rem.clone())),
                ));
            }
        }
        keys
    }

    /// Resolves a membership from its keys as written: expands a named class,
    /// and checks the membership's own rules. `in_for_some` says whether
    /// `witness` is allowed. Gives the membership, and the variable's
    /// [`Witness`] when its entry writes one.
    ///
    /// # Errors
    ///
    /// `membership_form` problems, each at the key that breaks a rule
    /// (`spec/format.md`, Resolving a case).
    ///
    /// ```
    /// use caliper_contracts::{
    ///     membership::Membership,
    ///     read::read_case,
    /// };
    ///
    /// let case = read_case(
    ///     "contract: {for_some: {h: {domain: int_ge_1, le: 64}}, accepts: {a: [h]}}",
    /// )
    /// .unwrap();
    /// let (m, witness) = Membership::resolve(&case.contract.for_some[0].value, true).unwrap();
    /// assert_eq!(m.to_string(), "{domain: int, ge: 1, le: 64}");
    /// assert_eq!(witness, None);
    /// ```
    pub fn resolve(
        decl: &MembershipDecl,
        in_for_some: bool,
    ) -> Result<(Membership, Option<Witness>), Problems> {
        let mut problems = Problems::default();
        let form = |problems: &mut Problems, at: &Path| {
            problems.add(at.clone(), ProblemCode::MembershipForm)
        };
        let at_of = |k: &Option<Located<Rat>>| k.as_ref().map(|l| l.at.clone());
        let ne_at = decl.ne.as_ref().map(|l| l.at.clone());

        // The domain, and the keys a named class sets.
        let (domain, class_keys): (Option<Domain>, &[(&str, &str)]) =
            match decl.domain.as_ref().map(|d| d.value.as_str()) {
                Some("int") => (Some(Domain::Int), &[]),
                Some("rat") => (Some(Domain::Rat), &[]),
                Some("int_ge_1") => (Some(Domain::Int), &[("ge", "1")]),
                Some("int_ge_0") => (Some(Domain::Int), &[("ge", "0")]),
                Some("int_ne_0") => (Some(Domain::Int), &[("ne", "0")]),
                Some("rat_gt_0") => (Some(Domain::Rat), &[("gt", "0")]),
                Some("rat_ge_0") => (Some(Domain::Rat), &[("ge", "0")]),
                Some("rat_ne_0") => (Some(Domain::Rat), &[("ne", "0")]),
                _ => {
                    if let Some(d) = &decl.domain {
                        form(&mut problems, &d.at);
                    }
                    (None, &[])
                }
            };

        let written = |key: &str| match key {
            "ge" => at_of(&decl.ge),
            "gt" => at_of(&decl.gt),
            "le" => at_of(&decl.le),
            "lt" => at_of(&decl.lt),
            _ => ne_at.clone(),
        };
        let pair = |key: &str| match key {
            "ge" => Some("gt"),
            "gt" => Some("ge"),
            "le" => Some("lt"),
            "lt" => Some("le"),
            _ => None,
        };
        let mut ge = decl.ge.as_ref().map(|l| l.value.clone());
        let mut gt = decl.gt.as_ref().map(|l| l.value.clone());
        // `ne`: a number, or a list of at least two, in increasing order.
        let mut ne = decl.ne.as_ref().and_then(|l| {
            let excluded = match &l.value {
                ExcludedDecl::One(v) => Some(Excluded::one(v.clone())),
                ExcludedDecl::List(vs) if vs.len() >= 2 => Excluded::new(vs.clone()),
                ExcludedDecl::List(_) => None,
            };
            if excluded.is_none() {
                form(&mut problems, &l.at);
            }
            excluded
        });
        for (key, value) in class_keys {
            for k in [Some(*key), pair(key)].into_iter().flatten() {
                if let Some(at) = written(k) {
                    form(&mut problems, &at);
                }
            }
            let v: Rat = value.parse().expect("a class's value is a number atom");
            match *key {
                "ge" => ge = Some(v),
                "gt" => gt = Some(v),
                _ => ne = Some(Excluded::one(v)),
            }
        }
        if let (Some(_), Some(at)) = (&decl.ge, at_of(&decl.gt)) {
            form(&mut problems, &at);
        }
        if let (Some(_), Some(at)) = (&decl.le, at_of(&decl.lt)) {
            form(&mut problems, &at);
        }

        // The residue class.
        let mut residue = None;
        match domain {
            Some(Domain::Rat) => {
                for at in [at_of(&decl.modulus), at_of(&decl.rem)]
                    .into_iter()
                    .flatten()
                {
                    form(&mut problems, &at);
                }
            }
            Some(Domain::Int) => {
                let modulus = decl.modulus.as_ref().map(|m| {
                    let ok = m.value.to_integer().filter(|n| n >= &BigInt::one());
                    if ok.is_none() {
                        form(&mut problems, &m.at);
                    }
                    ok
                });
                // Against a good `mod`, `rem` is an integer in [0, mod);
                // against a wrong one, only an integer; without one, wrong.
                let rem = decl.rem.as_ref().map(|r| {
                    let n = r.value.to_integer();
                    let fits = match (&n, &modulus) {
                        (Some(n), Some(Some(m))) => !n.is_negative() && n < m,
                        (Some(_), Some(None)) => true,
                        _ => false,
                    };
                    if !fits {
                        form(&mut problems, &r.at);
                    }
                    n
                });
                if let Some(Some(m)) = modulus {
                    let r = match rem {
                        Some(Some(r)) => r,
                        _ => BigInt::zero(),
                    };
                    residue = Residue::new(m, r);
                }
            }
            None => {}
        }

        // The witness: a word, in `for_some` only.
        let witness = decl.witness.as_ref().and_then(|w| {
            let parsed = Witness::parse(&w.value).filter(|_| in_for_some);
            if parsed.is_none() {
                form(&mut problems, &w.at);
            }
            parsed
        });

        match domain {
            Some(domain) if problems.is_empty() => {
                let mut m = Membership::of(domain);
                if let Some(v) = gt {
                    m = m.with_lower(v, true);
                } else if let Some(v) = ge {
                    m = m.with_lower(v, false);
                }
                if let Some(l) = &decl.lt {
                    m = m.with_upper(l.value.clone(), true);
                } else if let Some(l) = &decl.le {
                    m = m.with_upper(l.value.clone(), false);
                }
                if let Some(v) = ne {
                    m = m.with_excluded(v);
                }
                if let Some(r) = residue {
                    m = m.with_residue(r);
                }
                Ok((m, witness))
            }
            _ => Err(problems),
        }
    }
}

/// A value of a membership's key: the domain's word, or a number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MembershipValue {
    /// `int` or `rat`.
    Word(&'static str),
    /// A bound, `ne`, `mod` or `rem`.
    Number(Rat),
    /// `ne`, when it excludes more than one value: in increasing order.
    Numbers(Vec<Rat>),
}

impl fmt::Display for Membership {
    /// The membership, expanded, as a flow map: `{domain: int, ge: 1}`.
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        f.write_str("{")?;
        for (i, (k, v)) in self.keys().into_iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            match v {
                MembershipValue::Word(w) => write!(f, "{k}: {w}")?,
                MembershipValue::Number(n) => write!(f, "{k}: {n}")?,
                MembershipValue::Numbers(ns) => {
                    let ns: Vec<String> = ns.iter().map(|n| n.to_string()).collect();
                    write!(f, "{k}: [{}]", ns.join(", "))?
                }
            }
        }
        f.write_str("}")
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;
    use crate::read::read_case;

    fn resolve_params(text: &str) -> Vec<Result<String, Vec<String>>> {
        let case = read_case(&format!(
            "contract: {{params: {text}, for_some: {{}}, accepts: {{a: [1]}}}}\ninstances: {{}}"
        ))
        .unwrap();
        case.contract
            .params
            .unwrap()
            .iter()
            .map(|e| {
                Membership::resolve(&e.value, false)
                    .map(|(m, _)| m.to_string())
                    .map_err(|ps| ps.iter().map(|p| p.at.to_string()).collect())
            })
            .collect()
    }

    #[test]
    fn a_variable_s_witness_is_a_word() {
        let case = read_case(
            "contract: {for_some: {a: {domain: int, witness: public}, b: {domain: int, witness: internal}, \
             c: {domain: int}, d: {domain: int, witness: hidden}}, accepts: {x: [a]}}",
        )
        .unwrap();
        let got: Vec<Result<Option<Witness>, Vec<String>>> = case
            .contract
            .for_some
            .iter()
            .map(|e| {
                Membership::resolve(&e.value, true)
                    .map(|(_, w)| w)
                    .map_err(|ps| ps.iter().map(|p| p.at.to_string()).collect())
            })
            .collect();
        assert_eq!(
            got,
            [
                Ok(Some(Witness::Public)),
                Ok(Some(Witness::Internal)),
                Ok(None),
                Err(vec!["for_some.d.witness".to_string()]),
            ]
        );
    }

    #[test]
    fn witness_words_round_trip() {
        for w in [Witness::Public, Witness::Internal] {
            assert_eq!(Witness::parse(w.word()), Some(w));
            assert_eq!(w.to_string(), w.word());
        }
    }

    #[test]
    fn ne_lists_resolve_and_write() {
        let got = resolve_params(
            "{a: {domain: int, ge: 8, ne: [9, 10, 12, 15]}, b: {domain: rat, ne: 1/2}, \
             c: {domain: rat, ne: [-1, 1/2]}}",
        );
        assert_eq!(
            got,
            [
                Ok("{domain: int, ge: 8, ne: [9, 10, 12, 15]}".to_string()),
                Ok("{domain: rat, ne: 1/2}".to_string()),
                Ok("{domain: rat, ne: [-1, 1/2]}".to_string()),
            ]
        );
        let m = Membership::of(Domain::Int)
            .with_lower(Rat::from(8), false)
            .with_excluded(Excluded::new([9, 10, 12, 15].map(Rat::from).to_vec()).unwrap());
        let members: Vec<i64> = (0..20).filter(|n| m.contains(&Rat::from(*n))).collect();
        assert_eq!(members, [8, 11, 13, 14, 16, 17, 18, 19]);
        assert_eq!(
            crate::result::membership_doc(&m).to_yaml(),
            "domain: int\nge: 8\nne: [9, 10, 12, 15]\n"
        );
    }

    #[test]
    fn named_classes_expand() {
        let got = resolve_params(
            "{a: {domain: int_ge_1, le: 64}, b: {domain: rat_ne_0, gt: 1}, c: {domain: int_ge_0, mod: 4, rem: 2}}",
        );
        assert_eq!(
            got,
            [
                Ok("{domain: int, ge: 1, le: 64}".to_string()),
                Ok("{domain: rat, gt: 1, ne: 0}".to_string()),
                Ok("{domain: int, ge: 0, mod: 4, rem: 2}".to_string()),
            ]
        );
    }

    #[test]
    fn membership_form_problems() {
        let got = resolve_params(
            "{p: {domain: real}, q: {domain: rat, mod: 2}, r: {domain: int, gt: 0, ge: 1}, \
             s: {domain: int, rem: 1}, t: {domain: int, mod: 4, rem: 4}, u: {domain: int_ge_1, ge: 2}, \
             v: {domain: int, witness: internal}, w: {domain: int, mod: 1/2}, x: {domain: int_ge_1, gt: 0}, \
             y: {domain: int, ne: [3]}, z: {domain: int, ne: [3, 2]}, n: {domain: int, ne: []}, \
             o: {domain: int, ne: [2, 2]}, e: {domain: int_ne_0, ne: [1, 2]}}",
        );
        let errs: Vec<Vec<String>> = got.into_iter().map(|r| r.unwrap_err()).collect();
        assert_eq!(
            errs,
            [
                vec!["params.p.domain"],
                vec!["params.q.mod"],
                vec!["params.r.gt"],
                vec!["params.s.rem"],
                vec!["params.t.rem"],
                vec!["params.u.ge"],
                vec!["params.v.witness"],
                vec!["params.w.mod"],
                vec!["params.x.gt"],
                vec!["params.y.ne"],
                vec!["params.z.ne"],
                vec!["params.n.ne"],
                vec!["params.o.ne"],
                vec!["params.e.ne"],
            ]
        );
    }

    #[test]
    fn rem_against_a_wrong_mod_is_checked_only_to_be_an_integer() {
        let got = resolve_params(
            "{a: {domain: int, mod: 3/2, rem: 5}, b: {domain: int, mod: 0, rem: -1}, \
             c: {domain: int, mod: 0, rem: 1/2}, d: {domain: int, mod: 2, rem: 3}, \
             e: {domain: int, mod: 2, rem: -1}}",
        );
        let errs: Vec<Vec<String>> = got.into_iter().map(|r| r.unwrap_err()).collect();
        assert_eq!(
            errs,
            [
                vec!["params.a.mod"],
                vec!["params.b.mod"],
                vec!["params.c.mod", "params.c.rem"],
                vec!["params.d.rem"],
                vec!["params.e.rem"],
            ]
        );
    }

    #[test]
    fn the_cover_table() {
        let int = || Membership::of(Domain::Int);
        let r = |s: &str| s.parse::<Rat>().unwrap();
        let even = Residue::new(2.into(), 0.into()).unwrap();
        let mod4rem2 = Residue::new(4.into(), 2.into()).unwrap();
        let mod4rem0 = Residue::new(4.into(), 0.into()).unwrap();
        let cases = [
            (
                int().with_lower(r("1"), false),
                int().with_lower(r("0"), true),
                true,
            ),
            (
                int().with_lower(r("0"), true),
                int().with_lower(r("1"), false),
                false,
            ),
            (
                int().with_lower(r("2"), false),
                int().with_lower(r("1"), false),
                true,
            ),
            (
                int().with_lower(r("1"), true),
                int().with_lower(r("1"), true),
                true,
            ),
            (
                int().with_upper(r("4"), true),
                int().with_upper(r("4"), false),
                true,
            ),
            (
                int().with_upper(r("4"), false),
                int().with_upper(r("4"), true),
                false,
            ),
            (
                int().with_upper(r("3"), false),
                int().with_upper(r("4"), true),
                true,
            ),
            (Membership::of(Domain::Rat), int(), false),
            (
                int().with_lower(r("1"), false),
                Membership::rat_ne_0(),
                true,
            ),
            (int(), Membership::of(Domain::Rat).with_ne(r("1/2")), true),
            (
                int().with_residue(mod4rem2.clone()),
                int().with_residue(even.clone()),
                true,
            ),
            (
                int().with_residue(mod4rem0),
                int().with_residue(even.clone()),
                true,
            ),
            (
                int().with_residue(even),
                int().with_residue(mod4rem2),
                false,
            ),
            (
                int(),
                int().with_residue(Residue::new(1.into(), 0.into()).unwrap()),
                false,
            ),
            // `q` in an `ne` list: no member q, for each q.
            (
                int().with_lower(r("1"), false),
                int().with_excluded(Excluded::new(vec![r("-1"), r("0"), r("1/2")]).unwrap()),
                true,
            ),
            (
                int().with_lower(r("1"), false),
                int().with_excluded(Excluded::new(vec![r("0"), r("3")]).unwrap()),
                false,
            ),
            (
                int().with_excluded(Excluded::new(vec![r("0"), r("3")]).unwrap()),
                int().with_ne(r("3")),
                true,
            ),
        ];
        for (a, b, expected) in cases {
            assert_eq!(a.lies_within(&b), expected, "{a} within {b}");
        }
    }

    #[test]
    fn membership_contains() {
        let m = Membership::of(Domain::Int)
            .with_lower(Rat::from(2), false)
            .with_upper(Rat::from(64), true)
            .with_residue(Residue::new(32.into(), 2.into()).unwrap());
        let members: Vec<i64> = (0..100).filter(|n| m.contains(&Rat::from(*n))).collect();
        assert_eq!(members, [2, 34]);
        assert!(!Membership::rat_ne_0().contains(&Rat::zero()));
        assert!(Membership::rat_ne_0().contains(&"1/2".parse().unwrap()));
        assert!(!Membership::rat_gt_0().contains(&Rat::zero()));
    }

    fn arb_membership() -> impl Strategy<Value = (Membership, Vec<i64>)> {
        (
            prop::bool::ANY,
            prop::option::of((-6i64..6, prop::bool::ANY)),
            prop::option::of((-6i64..6, prop::bool::ANY)),
            prop::collection::btree_set(-12i64..12, 0..5),
            prop::option::of((1i64..5, 0i64..5)),
        )
            .prop_map(|(int, lower, upper, ne, residue)| {
                let mut m = Membership::of(if int { Domain::Int } else { Domain::Rat });
                if let Some((v, strict)) = lower {
                    m = m.with_lower(Rat::from(v), strict);
                }
                if let Some((v, strict)) = upper {
                    m = m.with_upper(Rat::from(v), strict);
                }
                if let Some((modulus, rem)) = residue {
                    let rem = rem % modulus;
                    m = m.with_residue(Residue::new(modulus.into(), rem.into()).unwrap());
                }
                let ne: Vec<i64> = ne.into_iter().collect();
                (m, ne)
            })
    }

    proptest! {
        /// A member of a membership with excluded values is a member of the
        /// same membership without them, and not one of them.
        #[test]
        fn contains_excludes_exactly_the_listed_values(
            (m, ne) in arb_membership(),
            num in -30i64..30,
            den in 1i64..4,
        ) {
            let q = Rat::ratio(num.into(), den.into()).unwrap();
            let with = match Excluded::new(ne.iter().copied().map(Rat::from).collect()) {
                Some(e) => m.clone().with_excluded(e),
                None => m.clone(),
            };
            let listed = ne.iter().any(|v| Rat::from(*v) == q);
            prop_assert_eq!(with.contains(&q), m.contains(&q) && !listed);
        }

        /// The cover rule is sound for excluded values: a membership that lies
        /// within one with excluded values holds none of them.
        #[test]
        fn lying_within_an_ne_list_holds_no_listed_value(
            (a, a_ne) in arb_membership(),
            (b, b_ne) in arb_membership(),
        ) {
            let excluded = |m: Membership, ne: &[i64]| match Excluded::new(ne.iter().copied().map(Rat::from).collect()) {
                Some(e) => m.with_excluded(e),
                None => m,
            };
            let a = excluded(a, &a_ne);
            let b = excluded(b, &b_ne);
            if a.lies_within(&b) {
                for v in &b_ne {
                    prop_assert!(!a.contains(&Rat::from(*v)));
                }
                for n in -30i64..30 {
                    let q = Rat::from(n);
                    prop_assert!(!a.contains(&q) || b.contains(&q), "{} in {} not in {}", q, a, b);
                }
            }
        }
    }
}
