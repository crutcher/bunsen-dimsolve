//! Exact rational values, and number atoms.
//!
//! Every value, coefficient and bound is a [`Rat`]: an exact rational with
//! unbounded numerator and denominator, always reduced (`spec/format.md`,
//! Numbers). There is no floating point anywhere.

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

/// An exact rational number, always in lowest terms with a positive
/// denominator.
///
/// It is written and read as a **number atom**: `-?natural(/positive)?`, with
/// no leading zeros.
///
/// ```
/// use dimsolve::rational::Rat;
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

    /// `self` raised to an integer power; `None` for zero to a negative power,
    /// or a non-integer exponent.
    ///
    /// The exponent's magnitude is limited to `u32`; a larger one gives `None`.
    pub fn checked_pow(
        &self,
        exponent: &Rat,
    ) -> Option<Rat> {
        let e = exponent.to_integer()?;
        let magnitude = e.abs().to_u32()?;
        if e.is_negative() && self.is_zero() {
            return None;
        }
        let p = Rat(BigRational::new(
            self.numer().pow(magnitude),
            self.denom().pow(magnitude),
        ));
        if e.is_negative() {
            Rat::one().checked_div(&p)
        } else {
            Some(p)
        }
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

    #[test]
    fn powers() {
        let p = |b: &str, e: i64| {
            b.parse::<Rat>()
                .unwrap()
                .checked_pow(&Rat::from(e))
                .map(|r| r.to_string())
        };
        assert_eq!(p("2", 10), Some("1024".into()));
        assert_eq!(p("2/3", -2), Some("9/4".into()));
        assert_eq!(p("0", 0), Some("1".into()));
        assert_eq!(p("0", -1), None);
        assert!(Rat::from(2).checked_pow(&"1/2".parse().unwrap()).is_none());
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
        #[test]
        fn printing_then_parsing_gives_the_value_back(r in rat()) {
            prop_assert_eq!(r.to_string().parse::<Rat>().unwrap(), r);
        }

        #[test]
        fn division_inverts_multiplication(a in rat(), b in rat()) {
            prop_assume!(!b.is_zero());
            prop_assert_eq!((a.clone() * b.clone()).checked_div(&b).unwrap(), a);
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
