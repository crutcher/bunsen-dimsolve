//! Polynomials and rational functions over symbols, with exact rank.
//!
//! L2 takes the rank of a set of affine equations over the values they read
//! treated as symbols (`spec/levels.md`, L2, Rank): each coefficient is a
//! rational function of the parameters and bound variables it reads, and the
//! rank is exact, by polynomial arithmetic, never by guessing values. This
//! module is that arithmetic.
//!
//! - A [`Symbol`] is a parameter, a bound variable, or an **atom**: a term that
//!   is not a rational function of what it reads, such as `[$pow, t, k]` or
//!   `[$max, k, 2]`, named by its written form, so that terms written the same
//!   way are one symbol.
//! - A [`Monomial`] is a product of symbols, each to a positive power. Its
//!   order is lexicographic, a monomial order, so a [`Poly`]'s leading term is
//!   well defined and exact division terminates.
//! - A [`Poly`] is a polynomial with [`Rat`] coefficients, and a [`RatFunc`] a
//!   quotient of two, the denominator nonzero. Arithmetic does not reduce a
//!   quotient by a common divisor, since zero tests and exact division need
//!   none; [`RatFunc::reduced`] does, by [`Poly::gcd`], for what reads a
//!   rational function's numerator.
//! - [`rank`] and [`determinant`] take a matrix of rational functions, scale
//!   each row to polynomials, and eliminate by Bareiss's fraction-free method,
//!   whose divisions are exact.

use std::{
    cmp::Ordering,
    collections::{
        BTreeMap,
        BTreeSet,
    },
    fmt,
};

use crate::{
    rational::Rat,
    system::{
        DivId,
        ParamId,
        Part,
        VarId,
    },
};

/// A symbol a coefficient reads: a parameter, a bound variable, a bound
/// quotient or remainder, or an atom, named by its written form.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Symbol {
    /// A parameter.
    Param(ParamId),
    /// A variable bound before the block.
    Var(VarId),
    /// An opened division's quotient or remainder, bound before the block:
    /// what every term of the division reads (`spec/levels.md`, L3).
    Part(DivId, Part),
    /// A term that is not a rational function of what it reads, by its
    /// written form.
    Atom(String),
}

/// A product of symbols, each to a positive power, ordered by symbol.
///
/// Monomials are ordered lexicographically: at the first symbol, in symbol
/// order, whose powers differ, the greater power is the greater monomial. That
/// is a monomial order: it is a well-order, and multiplying by a monomial
/// keeps it.
///
/// ```
/// use caliper_contracts::{
///     poly::{
///         Monomial,
///         Symbol,
///     },
///     system::ParamId,
/// };
///
/// let x = Monomial::of(Symbol::Param(ParamId(0)));
/// let y = Monomial::of(Symbol::Param(ParamId(1)));
/// assert!(x > y);
/// assert!(x.mul(&x) > x.mul(&y));
/// assert!(x.mul(&y) > x);
/// assert!(Monomial::one() < y);
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct Monomial(Vec<(Symbol, u32)>);

impl Monomial {
    /// The empty product, 1.
    pub fn one() -> Monomial {
        Monomial(Vec::new())
    }

    /// A symbol alone.
    pub fn of(s: Symbol) -> Monomial {
        Monomial(vec![(s, 1)])
    }

    /// Whether it is 1.
    pub fn is_one(&self) -> bool {
        self.0.is_empty()
    }

    /// The product of two monomials.
    pub fn mul(
        &self,
        other: &Monomial,
    ) -> Monomial {
        let mut powers: BTreeMap<Symbol, u32> = self.0.iter().cloned().collect();
        for (s, e) in &other.0 {
            *powers.entry(s.clone()).or_default() += e;
        }
        Monomial(powers.into_iter().collect())
    }

    /// The quotient of two monomials, when `other` divides this one.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     poly::{
    ///         Monomial,
    ///         Symbol,
    ///     },
    ///     system::ParamId,
    /// };
    ///
    /// let x = Monomial::of(Symbol::Param(ParamId(0)));
    /// let y = Monomial::of(Symbol::Param(ParamId(1)));
    /// assert_eq!(x.mul(&y).div(&y), Some(x.clone()));
    /// assert_eq!(x.div(&y), None);
    /// ```
    pub fn div(
        &self,
        other: &Monomial,
    ) -> Option<Monomial> {
        let mut powers: BTreeMap<Symbol, u32> = self.0.iter().cloned().collect();
        for (s, e) in &other.0 {
            let p = powers.get_mut(s)?;
            if *p < *e {
                return None;
            }
            *p -= e;
            if *p == 0 {
                powers.remove(s);
            }
        }
        Some(Monomial(powers.into_iter().collect()))
    }

    /// The power of a symbol in it, and the rest of it.
    fn split(
        &self,
        s: &Symbol,
    ) -> (u32, Monomial) {
        let power = self.0.iter().find(|(t, _)| t == s).map_or(0, |(_, e)| *e);
        let rest = self.0.iter().filter(|(t, _)| t != s).cloned().collect();
        (power, Monomial(rest))
    }
}

impl Ord for Monomial {
    fn cmp(
        &self,
        other: &Monomial,
    ) -> Ordering {
        let (mut a, mut b) = (self.0.iter(), other.0.iter());
        loop {
            match (a.next(), b.next()) {
                (None, None) => return Ordering::Equal,
                (Some(_), None) => return Ordering::Greater,
                (None, Some(_)) => return Ordering::Less,
                (Some((sa, ea)), Some((sb, eb))) => match sa.cmp(sb) {
                    Ordering::Equal if ea == eb => {}
                    Ordering::Equal => return ea.cmp(eb),
                    // The first symbol at which they differ is `sa`, which
                    // only `self` has.
                    Ordering::Less => return Ordering::Greater,
                    Ordering::Greater => return Ordering::Less,
                },
            }
        }
    }
}

impl PartialOrd for Monomial {
    fn partial_cmp(
        &self,
        other: &Monomial,
    ) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// A polynomial over symbols, with exact rational coefficients: a map from
/// each monomial to its coefficient, none of which is 0.
///
/// ```
/// use caliper_contracts::{
///     poly::{
///         Poly,
///         Symbol,
///     },
///     rational::Rat,
///     system::ParamId,
/// };
///
/// let k = Poly::symbol(Symbol::Param(ParamId(0)));
/// let one = Poly::constant(Rat::one());
/// // (k + 1)(k - 1) - k² + 1 = 0
/// let p = k.add(&one).mul(&k.sub(&one)).sub(&k.mul(&k)).add(&one);
/// assert!(p.is_zero());
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct Poly(BTreeMap<Monomial, Rat>);

impl Poly {
    /// The polynomial 0.
    pub fn zero() -> Poly {
        Poly(BTreeMap::new())
    }

    /// A constant.
    pub fn constant(c: Rat) -> Poly {
        let mut p = Poly::zero();
        p.add_term(Monomial::one(), c);
        p
    }

    /// A symbol.
    pub fn symbol(s: Symbol) -> Poly {
        let mut p = Poly::zero();
        p.add_term(Monomial::of(s), Rat::one());
        p
    }

    fn add_term(
        &mut self,
        m: Monomial,
        c: Rat,
    ) {
        if c.is_zero() {
            return;
        }
        let sum = match self.0.remove(&m) {
            Some(old) => old + c,
            None => c,
        };
        if !sum.is_zero() {
            self.0.insert(m, sum);
        }
    }

    /// Whether it is 0.
    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    /// Its value when it is a constant: 0, or a constant term alone.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     poly::{
    ///         Poly,
    ///         Symbol,
    ///     },
    ///     rational::Rat,
    ///     system::ParamId,
    /// };
    ///
    /// assert_eq!(Poly::zero().as_constant(), Some(Rat::zero()));
    /// assert_eq!(
    ///     Poly::constant(Rat::from(3)).as_constant(),
    ///     Some(Rat::from(3))
    /// );
    /// assert_eq!(Poly::symbol(Symbol::Param(ParamId(0))).as_constant(), None);
    /// ```
    pub fn as_constant(&self) -> Option<Rat> {
        match self.0.len() {
            0 => Some(Rat::zero()),
            1 => self.0.get(&Monomial::one()).cloned(),
            _ => None,
        }
    }

    /// Its leading term, the greatest monomial with its coefficient; `None`
    /// when it is 0.
    pub fn leading(&self) -> Option<(&Monomial, &Rat)> {
        self.0.last_key_value()
    }

    /// The sum.
    pub fn add(
        &self,
        other: &Poly,
    ) -> Poly {
        let mut out = self.clone();
        for (m, c) in &other.0 {
            out.add_term(m.clone(), c.clone());
        }
        out
    }

    /// The negation.
    pub fn neg(&self) -> Poly {
        Poly(
            self.0
                .iter()
                .map(|(m, c)| (m.clone(), -c.clone()))
                .collect(),
        )
    }

    /// The difference.
    pub fn sub(
        &self,
        other: &Poly,
    ) -> Poly {
        self.add(&other.neg())
    }

    /// The product by a constant.
    pub fn scale(
        &self,
        c: &Rat,
    ) -> Poly {
        if c.is_zero() {
            return Poly::zero();
        }
        Poly(
            self.0
                .iter()
                .map(|(m, x)| (m.clone(), x.clone() * c.clone()))
                .collect(),
        )
    }

    /// The product.
    pub fn mul(
        &self,
        other: &Poly,
    ) -> Poly {
        let mut out = Poly::zero();
        for (m, c) in &self.0 {
            for (n, d) in &other.0 {
                out.add_term(m.mul(n), c.clone() * d.clone());
            }
        }
        out
    }

    /// A power with a natural exponent.
    pub fn pow(
        &self,
        n: u32,
    ) -> Poly {
        (0..n).fold(Poly::constant(Rat::one()), |acc, _| acc.mul(self))
    }

    /// The exact quotient by `d`, when `d` divides it; `None` when it doesn't,
    /// or when `d` is 0.
    ///
    /// It divides by leading terms: when `d` divides the polynomial, each
    /// step's leading term is divisible by `d`'s, whatever the monomial order.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     poly::{
    ///         Poly,
    ///         Symbol,
    ///     },
    ///     rational::Rat,
    ///     system::ParamId,
    /// };
    ///
    /// let k = Poly::symbol(Symbol::Param(ParamId(0)));
    /// let m = Poly::symbol(Symbol::Param(ParamId(1)));
    /// let p = k.add(&m).mul(&k.sub(&Poly::constant(Rat::from(2))));
    /// assert_eq!(
    ///     p.exact_div(&k.add(&m)),
    ///     Some(k.sub(&Poly::constant(Rat::from(2))))
    /// );
    /// assert_eq!(p.exact_div(&m), None);
    /// ```
    pub fn exact_div(
        &self,
        d: &Poly,
    ) -> Option<Poly> {
        let (dm, dc) = d.leading()?;
        let mut q = Poly::zero();
        let mut r = self.clone();
        while let Some((rm, rc)) = r.leading() {
            let m = rm.div(dm)?;
            let c = rc.checked_div(dc)?;
            let mut t = Poly::zero();
            t.add_term(m, c);
            r = r.sub(&t.mul(d));
            q = q.add(&t);
        }
        Some(q)
    }

    /// The symbols it reads, in symbol order.
    pub fn symbols(&self) -> BTreeSet<Symbol> {
        self.0
            .keys()
            .flat_map(|m| m.0.iter().map(|(s, _)| s.clone()))
            .collect()
    }

    /// Its coefficients as a polynomial in one symbol, by power, each a
    /// polynomial in the others.
    fn coefficients_in(
        &self,
        s: &Symbol,
    ) -> Vec<Poly> {
        let mut out: Vec<Poly> = Vec::new();
        for (m, c) in &self.0 {
            let (e, rest) = m.split(s);
            let e = e as usize;
            if out.len() <= e {
                out.resize(e + 1, Poly::zero());
            }
            out[e].add_term(rest, c.clone());
        }
        out
    }

    /// Its degree in one symbol; 0 for the polynomial 0.
    fn degree_in(
        &self,
        s: &Symbol,
    ) -> usize {
        self.coefficients_in(s).len().saturating_sub(1)
    }

    /// `s` to the power `e`, times this.
    fn times_power(
        &self,
        s: &Symbol,
        e: usize,
    ) -> Poly {
        let e = u32::try_from(e).expect("a degree fits in u32");
        if e == 0 {
            return self.clone();
        }
        let m = Monomial(vec![(s.clone(), e)]);
        let mut out = Poly::zero();
        for (n, c) in &self.0 {
            out.add_term(n.mul(&m), c.clone());
        }
        out
    }

    /// Scaled so that its leading coefficient is 1; 0 stays 0.
    fn monic(&self) -> Poly {
        match self.leading() {
            Some((_, c)) => self.scale(
                &Rat::one()
                    .checked_div(c)
                    .expect("a leading coefficient is nonzero"),
            ),
            None => Poly::zero(),
        }
    }

    /// The greatest common divisor of its coefficients in `s`.
    fn content_in(
        &self,
        s: &Symbol,
    ) -> Poly {
        self.coefficients_in(s)
            .iter()
            .filter(|c| !c.is_zero())
            .fold(Poly::zero(), |g, c| g.gcd(c))
    }

    /// The greatest common divisor of two polynomials, with leading
    /// coefficient 1; 0 when both are 0. It is found by primitive
    /// pseudo-remainder sequences, in the first symbol either reads, with
    /// contents taken recursively in the others.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     poly::{
    ///         Poly,
    ///         Symbol,
    ///     },
    ///     rational::Rat,
    ///     system::ParamId,
    /// };
    ///
    /// let k = Poly::symbol(Symbol::Param(ParamId(0)));
    /// let m = Poly::symbol(Symbol::Param(ParamId(1)));
    /// let two = Poly::constant(Rat::from(2));
    /// // gcd((k + m)(k - 2), 3(k + m)(m + 2)) = k + m
    /// let a = k.add(&m).mul(&k.sub(&two));
    /// let b = k.add(&m).mul(&m.add(&two)).scale(&Rat::from(3));
    /// assert_eq!(a.gcd(&b), k.add(&m));
    /// assert_eq!(k.gcd(&m), Poly::constant(Rat::one()));
    /// ```
    pub fn gcd(
        &self,
        other: &Poly,
    ) -> Poly {
        if self.is_zero() {
            return other.monic();
        }
        if other.is_zero() {
            return self.monic();
        }
        let symbols: BTreeSet<Symbol> = self.symbols().union(&other.symbols()).cloned().collect();
        let Some(s) = symbols.first() else {
            return Poly::constant(Rat::one());
        };
        let (ca, cb) = (self.content_in(s), other.content_in(s));
        let content = ca.gcd(&cb);
        let primitive =
            |p: &Poly, c: &Poly| p.exact_div(c).expect("a content divides its polynomial");
        let (mut f, mut g) = (primitive(self, &ca), primitive(other, &cb));
        if f.degree_in(s) < g.degree_in(s) {
            std::mem::swap(&mut f, &mut g);
        }
        loop {
            if g.degree_in(s) == 0 {
                // g is primitive and free of s: a constant.
                return content.monic();
            }
            let r = f.pseudo_remainder(&g, s);
            if r.is_zero() {
                return content.mul(&g).monic();
            }
            let cr = r.content_in(s);
            f = g;
            g = primitive(&r, &cr);
        }
    }

    /// A multiple of the remainder of `self` by `d` as polynomials in `s`,
    /// by a power of `d`'s leading coefficient in `s`.
    fn pseudo_remainder(
        &self,
        d: &Poly,
        s: &Symbol,
    ) -> Poly {
        let dc = d.coefficients_in(s);
        let n = dc.len() - 1;
        let lead = &dc[n];
        let mut r = self.clone();
        while !r.is_zero() && r.degree_in(s) >= n {
            let rc = r.coefficients_in(s);
            let e = rc.len() - 1;
            r = r.mul(lead).sub(&d.mul(&rc[e]).times_power(s, e - n));
        }
        r
    }
}

impl fmt::Display for Poly {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        if self.is_zero() {
            return f.write_str("0");
        }
        let terms: Vec<String> = self
            .0
            .iter()
            .rev()
            .map(|(m, c)| {
                let mut factors = vec![c.to_string()];
                for (s, e) in &m.0 {
                    let name = match s {
                        Symbol::Param(p) => format!("p{}", p.0),
                        Symbol::Var(v) => format!("v{}", v.0),
                        Symbol::Part(d, Part::Quotient) => format!("k{}", d.0),
                        Symbol::Part(d, Part::Remainder) => format!("m{}", d.0),
                        Symbol::Atom(a) => a.clone(),
                    };
                    factors.push(if *e == 1 { name } else { format!("{name}^{e}") });
                }
                factors.join("·")
            })
            .collect();
        f.write_str(&terms.join(" + "))
    }
}

/// A rational function: a polynomial over a nonzero polynomial, not reduced.
///
/// ```
/// use caliper_contracts::{
///     poly::{
///         Poly,
///         RatFunc,
///         Symbol,
///     },
///     rational::Rat,
///     system::ParamId,
/// };
///
/// let k = RatFunc::from(Poly::symbol(Symbol::Param(ParamId(0))));
/// let one = RatFunc::constant(Rat::one());
/// // k / k - 1 is 0; 1 / k is not a constant.
/// assert!(k.div(&k).unwrap().sub(&one).is_zero());
/// assert_eq!(one.div(&k).unwrap().as_constant(), None);
/// assert_eq!(k.div(&k).unwrap().as_constant(), Some(Rat::one()));
/// assert!(one.div(&RatFunc::constant(Rat::zero())).is_none());
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RatFunc {
    num: Poly,
    den: Poly,
}

impl From<Poly> for RatFunc {
    fn from(p: Poly) -> RatFunc {
        RatFunc {
            num: p,
            den: Poly::constant(Rat::one()),
        }
    }
}

impl RatFunc {
    /// A constant.
    pub fn constant(c: Rat) -> RatFunc {
        RatFunc::from(Poly::constant(c))
    }

    /// A symbol.
    pub fn symbol(s: Symbol) -> RatFunc {
        RatFunc::from(Poly::symbol(s))
    }

    /// `num / den`, with a constant denominator folded into the numerator;
    /// `None` when `den` is 0.
    pub fn new(
        num: Poly,
        den: Poly,
    ) -> Option<RatFunc> {
        let c = den.as_constant();
        match c {
            Some(c) if c.is_zero() => None,
            Some(c) => Some(RatFunc::from(num.scale(&Rat::one().checked_div(&c)?))),
            None => Some(RatFunc { num, den }),
        }
    }

    /// The numerator.
    pub fn numerator(&self) -> &Poly {
        &self.num
    }

    /// The denominator, never 0.
    pub fn denominator(&self) -> &Poly {
        &self.den
    }

    /// Whether it is 0.
    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    /// The same function, reduced: its numerator and denominator divided by
    /// their greatest common divisor, and the denominator's leading
    /// coefficient 1.
    ///
    /// ```
    /// use caliper_contracts::{
    ///     poly::{
    ///         Poly,
    ///         RatFunc,
    ///         Symbol,
    ///     },
    ///     system::{
    ///         ParamId,
    ///         VarId,
    ///     },
    /// };
    ///
    /// let k = RatFunc::symbol(Symbol::Param(ParamId(0)));
    /// let n = RatFunc::symbol(Symbol::Var(VarId(0)));
    /// // k·n / n is k, which reads no n.
    /// let x = k.mul(&n).div(&n).unwrap();
    /// assert!(x.numerator().symbols().contains(&Symbol::Var(VarId(0))));
    /// assert_eq!(x.reduced(), k);
    /// ```
    pub fn reduced(&self) -> RatFunc {
        let g = self.num.gcd(&self.den);
        let num = self.num.exact_div(&g).expect("a gcd divides");
        let den = self.den.exact_div(&g).expect("a gcd divides");
        let (_, c) = den.leading().expect("a denominator is nonzero");
        let c = Rat::one()
            .checked_div(c)
            .expect("a leading coefficient is nonzero");
        RatFunc {
            num: num.scale(&c),
            den: den.scale(&c),
        }
    }

    /// Its value when it is a constant: when its numerator is a constant
    /// multiple of its denominator.
    pub fn as_constant(&self) -> Option<Rat> {
        let Some((_, nc)) = self.num.leading() else {
            return Some(Rat::zero());
        };
        let (_, dc) = self.den.leading()?;
        let c = nc.checked_div(dc)?;
        self.num.sub(&self.den.scale(&c)).is_zero().then_some(c)
    }

    /// The sum.
    pub fn add(
        &self,
        other: &RatFunc,
    ) -> RatFunc {
        if self.den == other.den {
            return RatFunc {
                num: self.num.add(&other.num),
                den: self.den.clone(),
            };
        }
        RatFunc {
            num: self.num.mul(&other.den).add(&other.num.mul(&self.den)),
            den: self.den.mul(&other.den),
        }
    }

    /// The negation.
    pub fn neg(&self) -> RatFunc {
        RatFunc {
            num: self.num.neg(),
            den: self.den.clone(),
        }
    }

    /// The difference.
    pub fn sub(
        &self,
        other: &RatFunc,
    ) -> RatFunc {
        self.add(&other.neg())
    }

    /// The product.
    pub fn mul(
        &self,
        other: &RatFunc,
    ) -> RatFunc {
        RatFunc::new(self.num.mul(&other.num), self.den.mul(&other.den))
            .expect("a product of nonzero denominators is nonzero")
    }

    /// The quotient; `None` when `other` is 0.
    pub fn div(
        &self,
        other: &RatFunc,
    ) -> Option<RatFunc> {
        if other.is_zero() {
            return None;
        }
        RatFunc::new(self.num.mul(&other.den), self.den.mul(&other.num))
    }

    /// A power with an integer exponent; `None` for a negative power of 0.
    pub fn pow(
        &self,
        n: i32,
    ) -> Option<RatFunc> {
        let up = RatFunc::new(
            self.num.pow(n.unsigned_abs()),
            self.den.pow(n.unsigned_abs()),
        )?;
        if n >= 0 {
            Some(up)
        } else {
            RatFunc::constant(Rat::one()).div(&up)
        }
    }
}

/// Each row scaled by the product of its entries' denominators: a matrix of
/// polynomials of the same rank, and each row's scale.
fn polynomial_rows(rows: &[Vec<RatFunc>]) -> (Vec<Vec<Poly>>, Vec<Poly>) {
    rows.iter()
        .map(|row| {
            let scale = row
                .iter()
                .fold(Poly::constant(Rat::one()), |acc, x| acc.mul(&x.den));
            let entries = (0..row.len())
                .map(|j| {
                    row.iter()
                        .enumerate()
                        .filter(|(i, _)| *i != j)
                        .fold(row[j].num.clone(), |acc, (_, x)| acc.mul(&x.den))
                })
                .collect();
            (entries, scale)
        })
        .unzip()
}

/// Bareiss's fraction-free elimination: the rank, the last pivot, and whether
/// an odd number of rows were swapped. Each entry after a step is a minor of
/// the matrix, so each division by the previous pivot is exact.
fn bareiss(mut m: Vec<Vec<Poly>>) -> (usize, Poly, bool) {
    let rows = m.len();
    let cols = m.first().map_or(0, Vec::len);
    let mut prev = Poly::constant(Rat::one());
    let mut r = 0;
    let mut odd = false;
    for c in 0..cols {
        if r == rows {
            break;
        }
        let Some(p) = (r..rows).find(|i| !m[*i][c].is_zero()) else {
            continue;
        };
        if p != r {
            m.swap(p, r);
            odd = !odd;
        }
        for i in r + 1..rows {
            for j in c + 1..cols {
                let x = m[r][c].mul(&m[i][j]).sub(&m[i][c].mul(&m[r][j]));
                m[i][j] = x
                    .exact_div(&prev)
                    .expect("a step of Bareiss's elimination divides exactly");
            }
            m[i][c] = Poly::zero();
        }
        prev = m[r][c].clone();
        r += 1;
    }
    (r, prev, odd)
}

/// The rank of a matrix of rational functions, exact: the greatest number of
/// rows independent over the rational functions in its symbols.
///
/// ```
/// use caliper_contracts::{
///     poly::{
///         RatFunc,
///         Symbol,
///         rank,
///     },
///     rational::Rat,
///     system::ParamId,
/// };
///
/// let c = |n: i64| RatFunc::constant(Rat::from(n));
/// let k = RatFunc::symbol(Symbol::Param(ParamId(0)));
/// // (1, k) and (k, k²) are dependent; (1, k) and (1, -1) are not.
/// assert_eq!(
///     rank(&[vec![c(1), k.clone()], vec![k.clone(), k.mul(&k)]]),
///     1
/// );
/// assert_eq!(rank(&[vec![c(1), k.clone()], vec![c(1), c(-1)]]), 2);
/// assert_eq!(rank(&[vec![c(0), c(0)]]), 0);
/// ```
pub fn rank(rows: &[Vec<RatFunc>]) -> usize {
    bareiss(polynomial_rows(rows).0).0
}

/// The determinant of a square matrix of rational functions, exact.
///
/// ```
/// use caliper_contracts::{
///     poly::{
///         RatFunc,
///         Symbol,
///         determinant,
///     },
///     rational::Rat,
///     system::ParamId,
/// };
///
/// let c = |n: i64| RatFunc::constant(Rat::from(n));
/// let k = RatFunc::symbol(Symbol::Param(ParamId(0)));
/// // | 1  k | = -1 - k
/// // | 1 -1 |
/// let det = determinant(&[vec![c(1), k.clone()], vec![c(1), c(-1)]]);
/// assert!(det.add(&c(1)).add(&k).is_zero());
/// // | k 1/k | = 0
/// // | 1 1/k² |
/// let inv = c(1).div(&k).unwrap();
/// let det =
///     determinant(&[vec![k.clone(), inv.clone()], vec![c(1), inv.mul(&inv)]]);
/// assert_eq!(det.as_constant(), Some(Rat::zero()));
/// ```
///
/// # Panics
///
/// When the matrix is not square.
pub fn determinant(rows: &[Vec<RatFunc>]) -> RatFunc {
    assert!(
        rows.iter().all(|r| r.len() == rows.len()),
        "a determinant's matrix is square"
    );
    if rows.is_empty() {
        return RatFunc::constant(Rat::one());
    }
    let (m, scales) = polynomial_rows(rows);
    let (r, last, odd) = bareiss(m);
    if r < rows.len() {
        return RatFunc::constant(Rat::zero());
    }
    let num = if odd { last.neg() } else { last };
    let den = scales
        .iter()
        .fold(Poly::constant(Rat::one()), |acc, s| acc.mul(s));
    RatFunc::new(num, den).expect("each row's scale is nonzero")
}

/// The rank of a matrix of rationals, by exact elimination.
///
/// ```
/// use caliper_contracts::{
///     poly::numeric_rank,
///     rational::Rat,
/// };
///
/// let r = |n: i64| Rat::from(n);
/// assert_eq!(numeric_rank(vec![vec![r(1), r(2)], vec![r(2), r(4)]]), 1);
/// ```
pub fn numeric_rank(mut m: Vec<Vec<Rat>>) -> usize {
    let rows = m.len();
    let cols = m.first().map_or(0, Vec::len);
    let mut r = 0;
    for c in 0..cols {
        if r == rows {
            break;
        }
        let Some(p) = (r..rows).find(|i| !m[*i][c].is_zero()) else {
            continue;
        };
        m.swap(p, r);
        for i in r + 1..rows {
            let f = m[i][c].checked_div(&m[r][c]).expect("the pivot is nonzero");
            for j in c..cols {
                let x = m[i][j].clone() - f.clone() * m[r][j].clone();
                m[i][j] = x;
            }
        }
        r += 1;
    }
    r
}

/// Solves a square system `m · x = rhs` of rationals by exact elimination;
/// `None` when it is singular.
///
/// ```
/// use caliper_contracts::{
///     poly::solve,
///     rational::Rat,
/// };
///
/// let r = |n: i64| Rat::from(n);
/// // h + 2w = 6, h - w = 3: h = 4, w = 1.
/// let x = solve(vec![vec![r(1), r(2)], vec![r(1), r(-1)]], vec![r(6), r(3)]);
/// assert_eq!(x, Some(vec![r(4), r(1)]));
/// assert_eq!(
///     solve(vec![vec![r(1), r(1)], vec![r(2), r(2)]], vec![r(1), r(2)]),
///     None
/// );
/// ```
///
/// # Panics
///
/// When the matrix is not square, or `rhs` is not as long as it.
pub fn solve(
    mut m: Vec<Vec<Rat>>,
    mut rhs: Vec<Rat>,
) -> Option<Vec<Rat>> {
    let n = m.len();
    assert!(
        rhs.len() == n && m.iter().all(|r| r.len() == n),
        "a square system"
    );
    for c in 0..n {
        let p = (c..n).find(|i| !m[*i][c].is_zero())?;
        m.swap(p, c);
        rhs.swap(p, c);
        for i in 0..n {
            if i == c || m[i][c].is_zero() {
                continue;
            }
            let f = m[i][c].checked_div(&m[c][c])?;
            for j in c..n {
                let x = m[i][j].clone() - f.clone() * m[c][j].clone();
                m[i][j] = x;
            }
            let y = rhs[i].clone() - f * rhs[c].clone();
            rhs[i] = y;
        }
    }
    (0..n).map(|i| rhs[i].checked_div(&m[i][i])).collect()
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn p(i: usize) -> RatFunc {
        RatFunc::symbol(Symbol::Param(ParamId(i)))
    }

    fn c(n: i64) -> RatFunc {
        RatFunc::constant(Rat::from(n))
    }

    #[test]
    fn rank_is_exact_over_symbols() {
        let k = p(0);
        // (k, 1) and (k², k): the second is k times the first.
        assert_eq!(
            rank(&[vec![k.clone(), c(1)], vec![k.mul(&k), k.clone()]]),
            1
        );
        // (1/k, 1) and (1, k): the second is k times the first.
        let inv = c(1).div(&k).unwrap();
        assert_eq!(rank(&[vec![inv, c(1)], vec![c(1), k.clone()]]), 1);
        // (k, 1) and (1, k): independent, though singular where k² = 1.
        assert_eq!(rank(&[vec![k.clone(), c(1)], vec![c(1), k.clone()]]), 2);
        // Three rows in two columns.
        assert_eq!(
            rank(&[vec![c(1), c(1)], vec![c(1), c(-1)], vec![k.clone(), c(0)]]),
            2
        );
        // A zero column is skipped.
        assert_eq!(
            rank(&[vec![c(0), c(1), k.clone()], vec![c(0), c(2), p(1)]]),
            2
        );
    }

    #[test]
    fn a_determinant_is_a_constant_or_not() {
        let k = p(0);
        let det = determinant(&[vec![c(1), k.clone()], vec![c(0), c(1)]]);
        assert_eq!(det.as_constant(), Some(Rat::one()));
        let det = determinant(&[vec![c(0), c(1)], vec![c(1), c(0)]]);
        assert_eq!(det.as_constant(), Some(Rat::from(-1)));
        let det = determinant(&[vec![k.clone(), c(0)], vec![c(0), c(1).div(&k).unwrap()]]);
        assert_eq!(det.as_constant(), Some(Rat::one()));
        let det = determinant(&[vec![k.clone(), c(1)], vec![c(1), k.clone()]]);
        assert_eq!(det.as_constant(), None);
    }

    /// A small polynomial over two parameters: a sum of up to three terms,
    /// each a small integer times powers below 3.
    fn poly() -> impl Strategy<Value = RatFunc> {
        prop::collection::vec((-3i64..4, 0u32..3, 0u32..3), 0..3).prop_map(|terms| {
            terms.into_iter().fold(c(0), |acc, (k, a, b)| {
                acc.add(
                    &c(k)
                        .mul(&p(0).pow(a as i32).unwrap())
                        .mul(&p(1).pow(b as i32).unwrap()),
                )
            })
        })
    }

    /// A matrix of up to four rows of three entries, some rows multiples or
    /// sums of others, so that some are dependent.
    fn matrix() -> impl Strategy<Value = Vec<Vec<RatFunc>>> {
        (
            prop::collection::vec(prop::collection::vec(poly(), 3), 1..4),
            prop::collection::vec((0usize..4, 0usize..4, poly()), 0..2),
        )
            .prop_map(|(mut rows, combos)| {
                for (a, b, f) in combos {
                    let (a, b) = (a % rows.len(), b % rows.len());
                    let row: Vec<RatFunc> = rows[a]
                        .iter()
                        .zip(&rows[b])
                        .map(|(x, y)| x.mul(&f).add(y))
                        .collect();
                    rows.push(row);
                }
                rows
            })
    }

    fn eval(
        f: &RatFunc,
        at: &[Rat; 2],
    ) -> Option<Rat> {
        let ev = |q: &Poly| {
            q.0.iter().fold(Rat::zero(), |acc, (m, coef)| {
                let v = m.0.iter().fold(coef.clone(), |v, (s, e)| {
                    let Symbol::Param(i) = s else { unreachable!() };
                    (0..*e).fold(v, |v, _| v * at[i.0].clone())
                });
                acc + v
            })
        };
        ev(&f.num).checked_div(&ev(&f.den))
    }

    proptest! {
        /// The rank does not depend on the order of the rows.
        #[test]
        fn the_rank_does_not_depend_on_the_order_of_the_rows(
            m in matrix(),
            seed in any::<u64>(),
        ) {
            let mut shuffled = m.clone();
            let mut state = seed | 1;
            for k in (1..shuffled.len()).rev() {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                shuffled.swap(k, (state % (k as u64 + 1)) as usize);
            }
            prop_assert_eq!(rank(&m), rank(&shuffled));
        }

        /// The rank over symbols is the greatest rank of the matrix at any
        /// values of them: at no values is it greater, and the rank of a
        /// square matrix is full exactly when its determinant is not 0.
        #[test]
        fn the_rank_bounds_every_numeric_rank(
            m in matrix(),
            at in prop::array::uniform2(-4i64..5),
        ) {
            let at = at.map(Rat::from);
            let values: Option<Vec<Vec<Rat>>> = m
                .iter()
                .map(|row| row.iter().map(|x| eval(x, &at)).collect())
                .collect();
            let r = rank(&m);
            if let Some(values) = values {
                prop_assert!(numeric_rank(values) <= r);
            }
            let square: Vec<Vec<RatFunc>> = m.iter().take(3).cloned().collect();
            if square.len() == 3 {
                let det = determinant(&square);
                prop_assert_eq!(det.is_zero(), rank(&square) < 3);
                if let (Some(d), Some(values)) = (
                    eval(&det, &at),
                    square.iter().map(|row| row.iter().map(|x| eval(x, &at)).collect()).collect::<Option<Vec<Vec<Rat>>>>(),
                ) {
                    prop_assert_eq!(d.is_zero(), numeric_rank(values) < 3);
                }
            }
        }

        /// Exact division gives back a factor.
        #[test]
        fn exact_division_gives_back_a_factor(a in poly(), b in poly()) {
            let (a, b) = (a.num, b.num);
            if !b.is_zero() {
                prop_assert_eq!(a.mul(&b).exact_div(&b), Some(a));
            }
        }

        /// Elimination agrees with substitution: a nonsingular system's
        /// solution satisfies each of its equations.
        #[test]
        fn a_solution_satisfies_its_system(
            m in prop::collection::vec(prop::collection::vec(-3i64..4, 3), 3),
            rhs in prop::collection::vec(-5i64..6, 3),
        ) {
            let m: Vec<Vec<Rat>> = m.into_iter().map(|r| r.into_iter().map(Rat::from).collect()).collect();
            let rhs: Vec<Rat> = rhs.into_iter().map(Rat::from).collect();
            match solve(m.clone(), rhs.clone()) {
                Some(x) => {
                    for (row, y) in m.iter().zip(&rhs) {
                        let lhs = row.iter().zip(&x).fold(Rat::zero(), |a, (c, v)| a + c.clone() * v.clone());
                        prop_assert_eq!(&lhs, y);
                    }
                }
                None => prop_assert!(numeric_rank(m) < 3),
            }
        }
    }

    /// A small polynomial over three parameters.
    fn poly3() -> impl Strategy<Value = Poly> {
        prop::collection::vec((-3i64..4, 0u32..3, 0u32..2, 0u32..2), 0..4).prop_map(|terms| {
            terms.into_iter().fold(Poly::zero(), |acc, (k, a, b, d)| {
                let x = |i: usize, e: u32| Poly::symbol(Symbol::Param(ParamId(i))).pow(e);
                acc.add(&x(0, a).mul(&x(1, b)).mul(&x(2, d)).scale(&Rat::from(k)))
            })
        })
    }

    /// A small polynomial over three parameters, not 0.
    fn nonzero_poly3() -> impl Strategy<Value = Poly> {
        (poly3(), 1i64..4).prop_map(|(p, k)| {
            if p.is_zero() {
                Poly::constant(Rat::from(k))
            } else {
                p
            }
        })
    }

    #[test]
    fn a_reduced_function_reads_what_it_is() {
        let (k, n) = (p(0), RatFunc::symbol(Symbol::Var(VarId(0))));
        // (k + n - n) / 1, and (k·n + n) / (n·k + n) = 1.
        assert_eq!(k.add(&n).sub(&n).reduced(), k);
        let x = k.mul(&n).add(&n).div(&n.mul(&k).add(&n)).unwrap();
        assert_eq!(x.reduced(), c(1));
        // (k² - 1) / (2k + 2) = (k - 1) / 2.
        let x = k.mul(&k).sub(&c(1)).div(&c(2).mul(&k).add(&c(2))).unwrap();
        assert_eq!(x.reduced(), k.sub(&c(1)).div(&c(2)).unwrap());
    }

    proptest! {
        /// The gcd of a·c and b·c is c's multiple, up to a constant, by the
        /// gcd of a and b; and it divides both.
        #[test]
        fn the_gcd_divides_both_and_is_greatest(a in poly3(), b in poly3(), common in nonzero_poly3()) {
            let (x, y) = (a.mul(&common), b.mul(&common));
            let g = x.gcd(&y);
            if x.is_zero() && y.is_zero() {
                prop_assert!(g.is_zero());
            } else {
                prop_assert!(x.exact_div(&g).is_some_and(|q| q.mul(&g) == x));
                prop_assert!(y.exact_div(&g).is_some_and(|q| q.mul(&g) == y));
                prop_assert_eq!(g.clone(), common.mul(&a.gcd(&b)).monic());
                prop_assert_eq!(g, y.gcd(&x));
            }
        }

        /// Reduction keeps the function: a reduced quotient is equal to it.
        #[test]
        fn reduction_keeps_the_function(a in poly3(), b in nonzero_poly3()) {
            let f = RatFunc::new(a, b).unwrap();
            prop_assert!(f.reduced().sub(&f).is_zero());
        }
    }
}
