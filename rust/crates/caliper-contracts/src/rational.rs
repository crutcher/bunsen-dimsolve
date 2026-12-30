//! Exact rational values, and number atoms.
//!
//! Every value, coefficient and bound is a [`Rat`]: an exact rational with
//! unbounded numerator and denominator, always reduced (`spec/format.md`,
//! Numbers). There is no floating point anywhere.
//!
//! Every value a case writes or a node takes is **bounded**: reduced, its
//! numerator and denominator are each at most [`BOUND`] in magnitude. A `Rat`
//! itself is not limited: [`Rat::is_bounded`] is the check, applied to results,
//! and [`Rat::bounded_pow`] decides from sizes when a power is past the bound,
//! before computing it.

use std::{
    fmt,
    ops::{
        Add,
        Mul,
        Neg,
        Sub,
    },
    str::FromStr,
};

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{
    One,
    Signed,
    ToPrimitive,
    Zero,
};

/// The largest integer a YAML document may hold: 2⁵³ − 1.
pub const YAML_INT_LIMIT: i64 = (1 << 53) - 1;

/// The bound on values: the largest magnitude of a bounded value's numerator
/// and denominator, 2⁵³ − 1, the same as [`YAML_INT_LIMIT`].
pub const BOUND: i64 = YAML_INT_LIMIT;

/// The bound's exponent limit (`spec/format.md`, Numbers): the largest `n` with
/// 2ⁿ bounded, 52, derived from [`BOUND`] so that it moves with it. A rational
/// other than 0, 1 and −1 has, reduced, a numerator or a denominator of
/// magnitude at least 2, so its power with an exponent past the limit in
/// magnitude is past the bound.
///
/// ```
/// use caliper_contracts::rational::{
///     EXPONENT_LIMIT,
///     Rat,
/// };
///
/// assert_eq!(EXPONENT_LIMIT, 52);
/// let two = Rat::from(2);
/// assert!(
///     two.bounded_pow(&Rat::from(i64::from(EXPONENT_LIMIT)))
///         .unwrap()
///         .is_ok()
/// );
/// assert!(
///     two.bounded_pow(&Rat::from(i64::from(EXPONENT_LIMIT) + 1))
///         .unwrap()
///         .is_err()
/// );
/// ```
pub const EXPONENT_LIMIT: u32 = BOUND.ilog2();

/// A fold from the left whose every partial result is bounded
/// (`spec/format.md`, Operators): the value of a `$add` or a `$mul` of the
/// values given, in order.
///
/// # Errors
///
/// [`PastBound`] when a partial result, or the result, is past the bound.
///
/// ```
/// use caliper_contracts::rational::{
///     PastBound,
///     Rat,
///     bounded_fold,
/// };
///
/// let n = Rat::from(1 << 30);
/// let inv = Rat::one().checked_div(&n).unwrap();
/// let mul = |a: &Rat, b: &Rat| a.clone() * b.clone();
/// // n·n = 2⁶⁰ is past the bound, though n·n·(1/n) = 2³⁰ is not.
/// assert_eq!(
///     bounded_fold(&[n.clone(), n.clone(), inv.clone()], mul),
///     Err(PastBound)
/// );
/// assert_eq!(bounded_fold(&[inv, n.clone(), n.clone()], mul), Ok(n));
/// ```
pub fn bounded_fold(
    xs: &[Rat],
    op: impl Fn(&Rat, &Rat) -> Rat,
) -> Result<Rat, PastBound> {
    let Some((first, rest)) = xs.split_first() else {
        unreachable!("a + or a * has an argument")
    };
    let mut acc = first.clone();
    for x in rest {
        acc = op(&acc, x).bounded()?;
    }
    Ok(acc)
}

/// A value past the bound (`spec/format.md`, Numbers).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PastBound;

impl fmt::Display for PastBound {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        f.write_str("past the bound, ±(2⁵³ − 1)")
    }
}

impl std::error::Error for PastBound {}

/// An exact rational number, always in lowest terms with a positive
/// denominator.
///
/// It is written and read as a **number atom**: `-?natural(/positive)?`, with
/// no leading zeros.
///
/// ```
/// use caliper_contracts::rational::Rat;
///
/// let r: Rat = "6/4".parse().unwrap();
/// assert_eq!(r.to_string(), "3/2");
/// assert_eq!((r.clone() + Rat::from(1)).to_string(), "5/2");
/// assert!("007".parse::<Rat>().is_err());
/// assert!(Rat::from(0).checked_div(&Rat::from(0)).is_none());
/// ```
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Rat(BigRational);

/// Text that is not a number atom.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotANumber;

impl fmt::Display for NotANumber {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        f.write_str("not a number atom")
    }
}

impl std::error::Error for NotANumber {}

impl Rat {
    /// Zero.
    pub fn zero() -> Rat {
        Rat(BigRational::zero())
    }

    /// One.
    pub fn one() -> Rat {
        Rat(BigRational::one())
    }

    /// The rational `numer / denom`, reduced; `None` when `denom` is zero.
    pub fn ratio(
        numer: BigInt,
        denom: BigInt,
    ) -> Option<Rat> {
        if denom.is_zero() {
            None
        } else {
            Some(Rat(BigRational::new(numer, denom)))
        }
    }

    /// The integer `n`.
    pub fn from_bigint(n: BigInt) -> Rat {
        Rat(BigRational::from_integer(n))
    }

    /// Whether the value is an integer.
    pub fn is_integer(&self) -> bool {
        self.0.is_integer()
    }

    /// Whether the value is zero.
    pub fn is_zero(&self) -> bool {
        self.0.is_zero()
    }

    /// Whether the value is below zero.
    pub fn is_negative(&self) -> bool {
        self.0.is_negative()
    }

    /// The numerator, in lowest terms; its sign is the value's.
    pub fn numer(&self) -> &BigInt {
        self.0.numer()
    }

    /// The denominator, in lowest terms: always positive.
    pub fn denom(&self) -> &BigInt {
        self.0.denom()
    }

    /// The value as an integer, when it is one.
    pub fn to_integer(&self) -> Option<BigInt> {
        self.is_integer().then(|| self.0.to_integer())
    }

    /// The value as an `i64`, when it is an integer within the YAML limit,
    /// ±(2⁵³ − 1).
    pub fn to_yaml_int(&self) -> Option<i64> {
        let n = self.to_integer()?.to_i64()?;
        (n.abs() <= YAML_INT_LIMIT).then_some(n)
    }

    /// Exact division; `None` when the divisor is zero.
    pub fn checked_div(
        &self,
        other: &Rat,
    ) -> Option<Rat> {
        if other.is_zero() {
            None
        } else {
            Some(Rat(&self.0 / &other.0))
        }
    }

    /// The floored quotient of `self` by a positive `divisor`: the integer `k`
    /// with `self = divisor·k + m` and `0 ≤ m < divisor`. `None` when the
    /// divisor is not positive.
    pub fn div_floor(
        &self,
        divisor: &Rat,
    ) -> Option<Rat> {
        if !divisor.0.is_positive() {
            return None;
        }
        let q = &self.0 / &divisor.0;
        Some(Rat(BigRational::from_integer(q.floor().to_integer())))
    }

    /// The remainder of `self` by a positive `divisor`, in `[0, divisor)`.
    /// `None` when the divisor is not positive.
    pub fn mod_floor(
        &self,
        divisor: &Rat,
    ) -> Option<Rat> {
        let k = self.div_floor(divisor)?;
        Some(Rat(&self.0 - &divisor.0 * &k.0))
    }

    /// Whether the value is bounded: its numerator and denominator are each at
    /// most [`BOUND`] in magnitude.
    ///
    /// ```
    /// use caliper_contracts::rational::Rat;
    ///
    /// let r = |s: &str| s.parse::<Rat>().unwrap();
    /// assert!(r("9007199254740991").is_bounded());
    /// assert!(r("-9007199254740991").is_bounded());
    /// assert!(!r("9007199254740992").is_bounded());
    /// assert!(!r("1/9007199254740992").is_bounded());
    /// // Checked once reduced.
    /// assert!(r("18014398509481982/2").is_bounded());
    /// ```
    pub fn is_bounded(&self) -> bool {
        let bound = BigInt::from(BOUND);
        self.numer().abs() <= bound && self.denom() <= &bound
    }

    /// The value, when it is bounded.
    ///
    /// # Errors
    ///
    /// [`PastBound`] when it is not.
    ///
    /// ```
    /// use caliper_contracts::rational::{
    ///     PastBound,
    ///     Rat,
    /// };
    ///
    /// assert_eq!(Rat::from(3).bounded(), Ok(Rat::from(3)));
    /// assert_eq!(Rat::from(1 << 53).bounded(), Err(PastBound));
    /// ```
    pub fn bounded(self) -> Result<Rat, PastBound> {
        if self.is_bounded() {
            Ok(self)
        } else {
            Err(PastBound)
        }
    }

    /// `self` raised to an integer power, when the result is bounded. `None`
    /// for zero to a negative power, or a non-integer exponent.
    ///
    /// Whether the result is past the bound is decided from the sizes of the
    /// base and the exponent before anything large is computed, so the cost is
    /// small whatever the exponent.
    ///
    /// ```
    /// use caliper_contracts::rational::{
    ///     PastBound,
    ///     Rat,
    /// };
    ///
    /// let r = |s: &str| s.parse::<Rat>().unwrap();
    /// assert_eq!(r("2/3").bounded_pow(&r("-2")), Some(Ok(r("9/4"))));
    /// assert_eq!(r("-1").bounded_pow(&r("387420489")), Some(Ok(r("-1"))));
    /// assert_eq!(r("2").bounded_pow(&r("53")), Some(Err(PastBound)));
    /// // 9^(9^9), decided without computing it.
    /// assert_eq!(r("9").bounded_pow(&r("387420489")), Some(Err(PastBound)));
    /// assert_eq!(r("0").bounded_pow(&r("-1")), None);
    /// assert_eq!(r("2").bounded_pow(&r("1/2")), None);
    /// ```
    pub fn bounded_pow(
        &self,
        exponent: &Rat,
    ) -> Option<Result<Rat, PastBound>> {
        let e = exponent.to_integer()?;
        if e.is_negative() && self.is_zero() {
            return None;
        }
        let one = BigInt::one();
        let numer = self.numer().abs();
        if numer <= one && self.denom() == &one {
            // 0, 1 or −1: the power is one of them.
            let value = if self.is_zero() {
                if e.is_zero() { Rat::one() } else { Rat::zero() }
            } else if self.is_negative() && e.is_odd() {
                -Rat::one()
            } else {
                Rat::one()
            };
            return Some(Ok(value));
        }
        // The numerator or the denominator is at least 2 in magnitude, so its
        // power past the exponent limit is past the bound.
        let magnitude = match e.abs().to_u32() {
            Some(m) if m <= EXPONENT_LIMIT => m,
            _ => return Some(Err(PastBound)),
        };
        let (n, d) = (self.numer().pow(magnitude), self.denom().pow(magnitude));
        let p = if e.is_negative() {
            Rat(BigRational::new(d, n))
        } else {
            Rat(BigRational::new(n, d))
        };
        Some(p.bounded())
    }

    /// The rational `k`-th root of `self`, for an integer `k ≥ 1`
    /// (`spec/levels.md`, L5, Inversion): where `k` is odd, the one root;
    /// where `k` is even, the root at or above 0. `None` when `k < 1`, or
    /// when there is no rational root: unless the absolute values of the
    /// numerator and the denominator are `k`-th powers, or where `k` is even
    /// and `self` is negative.
    ///
    /// Whether a root can exist is decided from sizes first, so the cost is
    /// small whatever `k`: a numerator or a denominator of `n` bits has no
    /// `k`-th root but 1 when `k ≥ n`.
    ///
    /// ```
    /// use caliper_contracts::rational::Rat;
    /// use num_bigint::BigInt;
    ///
    /// let r = |s: &str| s.parse::<Rat>().unwrap();
    /// let k = |n: i64| BigInt::from(n);
    /// assert_eq!(r("9/4").exact_root(&k(2)), Some(r("3/2")));
    /// assert_eq!(r("-8").exact_root(&k(3)), Some(r("-2")));
    /// assert_eq!(r("-4").exact_root(&k(2)), None);
    /// assert_eq!(r("7").exact_root(&k(2)), None);
    /// assert_eq!(r("1").exact_root(&k(9007199254740991)), Some(r("1")));
    /// assert_eq!(r("0").exact_root(&k(4)), Some(r("0")));
    /// assert_eq!(r("4").exact_root(&k(0)), None);
    /// ```
    pub fn exact_root(
        &self,
        k: &BigInt,
    ) -> Option<Rat> {
        if k < &BigInt::one() {
            return None;
        }
        if self.is_negative() && k.is_even() {
            return None;
        }
        let numer = self.numer().abs();
        let denom = self.denom().clone();
        let bits = numer.bits().max(denom.bits());
        // A root with a numerator or a denominator of 2 or more has a k-th
        // power of at least 2^k, of at least k + 1 bits.
        let k = match k.to_u32() {
            Some(k) if u64::from(k) < bits => k,
            _ if numer <= BigInt::one() && denom == BigInt::one() => {
                return Some(self.clone());
            }
            _ => return None,
        };
        let (n, d) = (numer.nth_root(k), denom.nth_root(k));
        if n.pow(k) != numer || d.pow(k) != denom {
            return None;
        }
        let n = if self.is_negative() { -n } else { n };
        Some(Rat(BigRational::new(n, d)))
    }

    /// The integer `n` with `baseⁿ = self`, for a positive `base` other than 1
    /// (`spec/levels.md`, L5, Inversion): there is at most one. `None` when
    /// `base` is not positive, or is 1, or when `self` is no integer power of
    /// it.
    ///
    /// ```
    /// use caliper_contracts::rational::Rat;
    /// use num_bigint::BigInt;
    ///
    /// let r = |s: &str| s.parse::<Rat>().unwrap();
    /// assert_eq!(r("8").exact_log(&r("2")), Some(BigInt::from(3)));
    /// assert_eq!(r("4").exact_log(&r("1/2")), Some(BigInt::from(-2)));
    /// assert_eq!(r("1").exact_log(&r("3")), Some(BigInt::from(0)));
    /// assert_eq!(r("6").exact_log(&r("3")), None);
    /// assert_eq!(r("-8").exact_log(&r("2")), None);
    /// assert_eq!(r("1").exact_log(&r("1")), None);
    /// ```
    pub fn exact_log(
        &self,
        base: &Rat,
    ) -> Option<BigInt> {
        if !base.0.is_positive() || base.0.is_one() || !self.0.is_positive() {
            return None;
        }
        if self.0.is_one() {
            return Some(BigInt::zero());
        }
        // With b > 1 and w > 1: b = p/q in lowest terms, so bᵐ = pᵐ/qᵐ in
        // lowest terms, and w = bᵐ needs w's numerator to be pᵐ, with p ≥ 2.
        let (b, flip_base) = if base.0 > BigRational::one() {
            (base.clone(), false)
        } else {
            (Rat(base.0.recip()), true)
        };
        let (w, flip_value) = if self.0 > BigRational::one() {
            (self.clone(), false)
        } else {
            (Rat(self.0.recip()), true)
        };
        let (p, q) = (b.numer(), b.denom());
        let (mut pm, mut qm) = (p.clone(), q.clone());
        let mut m = BigInt::one();
        while &pm < w.numer() {
            pm *= p;
            qm *= q;
            m += 1;
        }
        if &pm != w.numer() || &qm != w.denom() {
            return None;
        }
        Some(if flip_base != flip_value { -m } else { m })
    }

    /// Whether `self` is congruent to `rem` modulo `modulus`: an integer `rem +
    /// modulus·k`.
    pub fn congruent(
        &self,
        modulus: &BigInt,
        rem: &BigInt,
    ) -> bool {
        match self.to_integer() {
            Some(n) => (n - rem).mod_floor(modulus).is_zero(),
            None => false,
        }
    }
}

impl Default for Rat {
    /// Zero.
    fn default() -> Rat {
        Rat::zero()
    }
}

impl From<i64> for Rat {
    fn from(n: i64) -> Rat {
        Rat(BigRational::from_integer(BigInt::from(n)))
    }
}

impl FromStr for Rat {
    type Err = NotANumber;

    /// Parses a number atom: `-?natural(/positive)?`, with no leading zeros.
    fn from_str(text: &str) -> Result<Rat, NotANumber> {
        fn natural(s: &str) -> bool {
            s == "0" || positive(s)
        }
        fn positive(s: &str) -> bool {
            let b = s.as_bytes();
            !b.is_empty() && (b'1'..=b'9').contains(&b[0]) && b.iter().all(u8::is_ascii_digit)
        }
        let body = text.strip_prefix('-').unwrap_or(text);
        let (numer, denom) = match body.split_once('/') {
            Some((n, d)) => (n, Some(d)),
            None => (body, None),
        };
        if !natural(numer) || denom.is_some_and(|d| !positive(d)) {
            return Err(NotANumber);
        }
        let mut n: BigInt = numer.parse().map_err(|_| NotANumber)?;
        if text.starts_with('-') {
            n = -n;
        }
        let d: BigInt = match denom {
            Some(d) => d.parse().map_err(|_| NotANumber)?,
            None => BigInt::one(),
        };
        Rat::ratio(n, d).ok_or(NotANumber)
    }
}

impl fmt::Display for Rat {
    /// Writes the number atom, reduced, and a whole number without a
    /// denominator.
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        if self.0.is_integer() {
            write!(f, "{}", self.0.numer())
        } else {
            write!(f, "{}/{}", self.0.numer(), self.0.denom())
        }
    }
}

impl Add for Rat {
    type Output = Rat;

    fn add(
        self,
        rhs: Rat,
    ) -> Rat {
        Rat(self.0 + rhs.0)
    }
}

impl Sub for Rat {
    type Output = Rat;

    fn sub(
        self,
        rhs: Rat,
    ) -> Rat {
        Rat(self.0 - rhs.0)
    }
}

impl Mul for Rat {
    type Output = Rat;

    fn mul(
        self,
        rhs: Rat,
    ) -> Rat {
        Rat(self.0 * rhs.0)
    }
}

impl Neg for Rat {
    type Output = Rat;

    fn neg(self) -> Rat {
        Rat(-self.0)
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn rat() -> impl Strategy<Value = Rat> {
        (any::<i64>(), 1..i64::MAX).prop_map(|(n, d)| {
            Rat::ratio(BigInt::from(n), BigInt::from(d)).expect("nonzero denominator")
        })
    }

    fn small_rat() -> impl Strategy<Value = Rat> {
        (-20i64..20, 1i64..20).prop_map(|(n, d)| {
            Rat::ratio(BigInt::from(n), BigInt::from(d)).expect("nonzero denominator")
        })
    }

    /// A bounded value: small, near 2³⁰, or near the bound, of either sign,
    /// now and then a reciprocal.
    fn bounded_value() -> impl Strategy<Value = Rat> {
        (
            prop_oneof![-20i64..20, (1i64 << 29)..(1i64 << 31), (BOUND - 4)..=BOUND],
            any::<bool>(),
            prop::bool::weighted(0.2),
        )
            .prop_map(|(n, neg, recip)| {
                let x = Rat::from(if neg { -n } else { n });
                if recip && !x.is_zero() {
                    Rat::one().checked_div(&x).unwrap()
                } else {
                    x
                }
            })
    }

    #[test]
    fn number_atoms() {
        for (text, printed) in [
            ("0", "0"),
            ("12", "12"),
            ("-3", "-3"),
            ("3/2", "3/2"),
            ("-129/32", "-129/32"),
            ("6/4", "3/2"),
            ("20/2", "10"),
            ("-0", "0"),
            ("123456789012345678901", "123456789012345678901"),
        ] {
            assert_eq!(text.parse::<Rat>().unwrap().to_string(), printed, "{text}");
        }
        for text in [
            "", "-", "007", "01", "1/0", "1/01", "+1", "1.5", "1e3", "1/", "/2", "--1", "1/-2",
            " 1",
        ] {
            assert!(text.parse::<Rat>().is_err(), "{text}");
        }
    }

    #[test]
    fn floored_division() {
        let q = |a: i64, b: i64| Rat::from(a).div_floor(&Rat::from(b)).unwrap().to_string();
        let m = |a: i64, b: i64| Rat::from(a).mod_floor(&Rat::from(b)).unwrap().to_string();
        assert_eq!((q(7, 2), m(7, 2)), ("3".into(), "1".into()));
        assert_eq!((q(-7, 2), m(-7, 2)), ("-4".into(), "1".into()));
        assert!(Rat::from(1).div_floor(&Rat::from(0)).is_none());
        assert!(Rat::from(1).div_floor(&Rat::from(-1)).is_none());
    }

    fn pow(
        base: &str,
        exponent: &str,
    ) -> Option<Result<String, PastBound>> {
        base.parse::<Rat>()
            .unwrap()
            .bounded_pow(&exponent.parse().unwrap())
            .map(|r| r.map(|r| r.to_string()))
    }

    #[test]
    fn powers() {
        assert_eq!(pow("2", "10"), Some(Ok("1024".into())));
        assert_eq!(pow("2/3", "-2"), Some(Ok("9/4".into())));
        assert_eq!(pow("-2/3", "3"), Some(Ok("-8/27".into())));
        assert_eq!(pow("0", "0"), Some(Ok("1".into())));
        assert_eq!(pow("0", "5"), Some(Ok("0".into())));
        assert_eq!(pow("-1", "4"), Some(Ok("1".into())));
        assert_eq!(pow("-1", "-3"), Some(Ok("-1".into())));
        assert_eq!(pow("0", "-1"), None);
        assert_eq!(pow("2", "1/2"), None);
    }

    #[test]
    fn powers_past_the_bound() {
        assert_eq!(pow("2", "52"), Some(Ok("4503599627370496".into())));
        assert_eq!(pow("2", "53"), Some(Err(PastBound)));
        assert_eq!(pow("2", "-53"), Some(Err(PastBound)));
        assert_eq!(pow("1/2", "53"), Some(Err(PastBound)));
        assert_eq!(pow("3", "33"), Some(Ok("5559060566555523".into())));
        assert_eq!(pow("3", "34"), Some(Err(PastBound)));
        assert_eq!(
            pow("9007199254740991", "1"),
            Some(Ok("9007199254740991".into()))
        );
        assert_eq!(pow("9007199254740991", "2"), Some(Err(PastBound)));
        // Exponents past what any machine word holds are decided from sizes.
        assert_eq!(pow("9", "387420489"), Some(Err(PastBound)));
        assert_eq!(
            pow("2", "-123456789012345678901234567890"),
            Some(Err(PastBound))
        );
        assert_eq!(
            pow("-1", "123456789012345678901234567891"),
            Some(Ok("-1".into()))
        );
    }

    #[test]
    fn bounds() {
        let r = |s: &str| s.parse::<Rat>().unwrap();
        assert!(Rat::from(BOUND).is_bounded());
        assert!(Rat::from(-BOUND).is_bounded());
        assert!(!Rat::from(BOUND + 1).is_bounded());
        assert!(!Rat::from(-BOUND - 1).is_bounded());
        assert!(r("1/9007199254740991").is_bounded());
        assert!(!r("1/9007199254740992").is_bounded());
        assert!(r("-9007199254740991/9007199254740990").is_bounded());
        assert!(r("18014398509481982/2").is_bounded());
    }

    #[test]
    fn congruence() {
        let two = BigInt::from(2);
        assert!(Rat::from(4).congruent(&two, &BigInt::zero()));
        assert!(Rat::from(-3).congruent(&two, &BigInt::one()));
        assert!(!Rat::from(3).congruent(&two, &BigInt::zero()));
        assert!(
            !"1/2"
                .parse::<Rat>()
                .unwrap()
                .congruent(&BigInt::one(), &BigInt::zero())
        );
    }

    proptest! {
        /// A bounded fold is the binary fold from the left, and is past the
        /// bound exactly when one of its partial results, or its result, is.
        #[test]
        fn a_bounded_fold_is_the_binary_fold_unless_a_partial_is_past(
            xs in prop::collection::vec(bounded_value(), 2..6),
            product in any::<bool>(),
        ) {
            let op = |a: &Rat, b: &Rat| if product { a.clone() * b.clone() } else { a.clone() + b.clone() };
            let mut partials = vec![xs[0].clone()];
            for x in &xs[1..] {
                let next = op(partials.last().unwrap(), x);
                partials.push(next);
            }
            let past = partials[1..].iter().any(|p| !p.is_bounded());
            match bounded_fold(&xs, op) {
                Ok(v) => {
                    prop_assert!(!past);
                    prop_assert_eq!(&v, partials.last().unwrap());
                }
                Err(PastBound) => prop_assert!(past),
            }
        }

        #[test]
        fn printing_then_parsing_gives_the_value_back(r in rat()) {
            prop_assert_eq!(r.to_string().parse::<Rat>().unwrap(), r);
        }

        #[test]
        fn division_inverts_multiplication(a in rat(), b in rat()) {
            prop_assume!(!b.is_zero());
            prop_assert_eq!((a.clone() * b.clone()).checked_div(&b).unwrap(), a);
        }

        /// A bounded power is the repeated product, and a power past the bound
        /// is a product past it.
        #[test]
        fn a_bounded_power_is_the_repeated_product(
            base in prop_oneof![rat(), small_rat()],
            e in -60i64..60,
        ) {
            prop_assume!(e >= 0 || !base.is_zero());
            let mut product = Rat::one();
            for _ in 0..e.unsigned_abs() {
                product = product * base.clone();
            }
            if e < 0 {
                product = Rat::one().checked_div(&product).unwrap();
            }
            match base.bounded_pow(&Rat::from(e)).unwrap() {
                Ok(p) => {
                    prop_assert!(p.is_bounded());
                    prop_assert_eq!(p, product);
                }
                Err(PastBound) => prop_assert!(!product.is_bounded()),
            }
        }

        /// An exact root is a root, and every root is found: the `k`-th root
        /// of a power `qᵏ` is `q`, or `|q|` where `k` is even; and a root
        /// found of any value, raised to the `k`-th power, gives that value.
        #[test]
        fn an_exact_root_is_the_root_of_a_power(
            q in prop_oneof![small_rat(), bounded_value()],
            v in prop_oneof![rat(), small_rat()],
            k in 1i64..60,
        ) {
            let kk = BigInt::from(k);
            if let Some(Ok(p)) = q.bounded_pow(&Rat::from(k)) {
                let expected = if k % 2 == 0 && q.is_negative() { -q.clone() } else { q.clone() };
                prop_assert_eq!(p.exact_root(&kk), Some(expected));
            }
            if let Some(r) = v.exact_root(&kk) {
                prop_assert!(k % 2 == 1 || !r.is_negative());
                let product = (0..k).fold(Rat::one(), |acc, _| acc * r.clone());
                prop_assert_eq!(product, v);
            }
        }

        /// An exact log is the exponent of a power: the log of `cⁿ` by `c` is
        /// `n`, for a positive `c` other than 1; and a log found of any value
        /// gives that value back as a power.
        #[test]
        fn an_exact_log_is_the_exponent_of_a_power(
            c in (1i64..20, 1i64..20).prop_map(|(p, q)| {
                // A positive base other than 1.
                let p = if p == q { p + 1 } else { p };
                Rat::ratio(BigInt::from(p), BigInt::from(q)).expect("nonzero denominator")
            }),
            v in prop_oneof![rat(), small_rat()],
            n in -60i64..60,
        ) {
            if let Some(Ok(p)) = c.bounded_pow(&Rat::from(n)) {
                prop_assert_eq!(p.exact_log(&c), Some(BigInt::from(n)));
            }
            if let Some(m) = v.exact_log(&c) {
                let m = m.to_i64().expect("a small log");
                let p = (0..m.unsigned_abs()).fold(Rat::one(), |acc, _| acc * c.clone());
                let p = if m < 0 { Rat::one().checked_div(&p).unwrap() } else { p };
                prop_assert_eq!(p, v);
            }
        }

        #[test]
        fn floored_division_splits_a_value(a in rat(), b in rat()) {
            prop_assume!(!b.is_zero());
            let b = if b.is_negative() { -b } else { b };
            let k = a.div_floor(&b).unwrap();
            let m = a.mod_floor(&b).unwrap();
            prop_assert!(k.is_integer());
            prop_assert!(!m.is_negative() && m < b);
            prop_assert_eq!(b * k + m, a);
        }
    }
}
