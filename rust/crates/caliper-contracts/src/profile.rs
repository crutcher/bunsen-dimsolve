//! Levels, extensions, profiles and guarantees.
//!
//! A [`Profile`] is a [`Level`] plus a set of [`Extension`]s
//! (`spec/levels.md`). An implementation states the profile it implements, and
//! the [`Guarantee`]s it makes (`spec/stages.md`, Outcomes and reports). A
//! conformance result is made under one profile, and the corpus names it by the profile's [label](Profile::label).

use std::{
    collections::BTreeSet,
    fmt,
};

/// A level: how much an implementation solves, which terms its determination
/// may invert, open or split (`spec/levels.md`, What a level cuts).
///
/// A level never limits what is read: every level reads, resolves and
/// evaluates forward the whole language. Levels are cumulative, so they are
/// ordered: `L0 < L1 < … < L5`.
///
/// ```
/// use caliper_contracts::profile::Level;
///
/// assert!(Level::L0 < Level::L3);
/// assert_eq!(Level::parse("L2"), Some(Level::L2));
/// assert_eq!(Level::L4.to_string(), "L4");
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Level {
    /// Ground evaluation: no inversion.
    L0,
    /// Triangular inversion.
    L1,
    /// Simultaneous affine systems.
    L2,
    /// Quasi-affine: `$div`, `$mod`, `$floor` and `$ceil`.
    L3,
    /// Piecewise quasi-affine: `$min`, `$max`, `$abs`, `$if`, and the
    /// comparison relations.
    L4,
    /// Powers: `$pow`.
    L5,
}

impl Level {
    /// Every level, in order.
    pub const ALL: [Level; 6] = [
        Level::L0,
        Level::L1,
        Level::L2,
        Level::L3,
        Level::L4,
        Level::L5,
    ];

    /// Parses a level's name, `L0` to `L5`.
    ///
    /// ```
    /// use caliper_contracts::profile::Level;
    ///
    /// assert_eq!(Level::parse("L5"), Some(Level::L5));
    /// assert_eq!(Level::parse("L6"), None);
    /// ```
    pub fn parse(text: &str) -> Option<Level> {
        Level::ALL.into_iter().find(|l| l.name() == text)
    }

    /// The level's name, as a result writes it.
    pub fn name(self) -> &'static str {
        match self {
            Level::L0 => "L0",
            Level::L1 => "L1",
            Level::L2 => "L2",
            Level::L3 => "L3",
            Level::L4 => "L4",
            Level::L5 => "L5",
        }
    }
}

impl fmt::Display for Level {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// A named capability outside the series of levels.
///
/// Extensions are ordered as `spec/levels.md`'s table lists them, which is the
/// order a profile's label writes them in.
///
/// ```
/// use caliper_contracts::profile::Extension;
///
/// assert_eq!(Extension::parse("latent"), Some(Extension::Latent));
/// assert!(Extension::Monomial < Extension::Latent);
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Extension {
    /// Systems of pure products of unknowns.
    Monomial,
    /// Internal `for_some` variables the rounds leave unbound.
    Latent,
    /// Stride-interval propagation.
    Propagate,
    /// Observed shapes that are expressions.
    Symbolic,
}

impl Extension {
    /// Every extension, in the spec's order.
    pub const ALL: [Extension; 4] = [
        Extension::Monomial,
        Extension::Latent,
        Extension::Propagate,
        Extension::Symbolic,
    ];

    /// Parses an extension's name.
    pub fn parse(text: &str) -> Option<Extension> {
        Extension::ALL.into_iter().find(|e| e.name() == text)
    }

    /// The level the extension requires: a profile has it only on top of
    /// that level or a higher one (`spec/levels.md`, Extensions).
    ///
    /// ```
    /// use caliper_contracts::profile::{
    ///     Extension,
    ///     Level,
    /// };
    ///
    /// assert_eq!(Extension::Latent.requires(), Level::L2);
    /// assert_eq!(Extension::Propagate.requires(), Level::L1);
    /// ```
    pub fn requires(self) -> Level {
        match self {
            Extension::Monomial | Extension::Latent | Extension::Symbolic => Level::L2,
            Extension::Propagate => Level::L1,
        }
    }

    /// The extension's name, as a result writes it.
    pub fn name(self) -> &'static str {
        match self {
            Extension::Monomial => "monomial",
            Extension::Latent => "latent",
            Extension::Propagate => "propagate",
            Extension::Symbolic => "symbolic",
        }
    }
}

impl fmt::Display for Extension {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// A level plus extensions: what an implementation implements, or what a result
/// was made under.
///
/// ```
/// use caliper_contracts::profile::{
///     Extension,
///     Level,
///     Profile,
/// };
///
/// let p = Profile::new(Level::L5, [Extension::Latent]);
/// assert_eq!(p.label(), "L5-latent");
/// assert_eq!(Profile::parse_label("L5-latent"), Some(p.clone()));
/// assert!(Profile::of_level(Level::L0).within(&p));
/// assert!(!p.within(&Profile::of_level(Level::L5)));
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Profile {
    level: Level,
    extensions: BTreeSet<Extension>,
}

impl Profile {
    /// A profile of a level and extensions.
    pub fn new(
        level: Level,
        extensions: impl IntoIterator<Item = Extension>,
    ) -> Profile {
        Profile {
            level,
            extensions: extensions.into_iter().collect(),
        }
    }

    /// A profile of a level alone.
    pub fn of_level(level: Level) -> Profile {
        Profile::new(level, [])
    }

    /// The profile's level.
    pub fn level(&self) -> Level {
        self.level
    }

    /// The profile's extensions, in the spec's order.
    pub fn extensions(&self) -> impl Iterator<Item = Extension> + '_ {
        self.extensions.iter().copied()
    }

    /// Whether the profile has an extension.
    pub fn has(
        &self,
        extension: Extension,
    ) -> bool {
        self.extensions.contains(&extension)
    }

    /// Whether everything this profile admits, `other` admits too: its level is
    /// no higher, and its extensions are among `other`'s.
    pub fn within(
        &self,
        other: &Profile,
    ) -> bool {
        self.level <= other.level && self.extensions.is_subset(&other.extensions)
    }

    /// Whether the profile is below `other` (`spec/levels.md`): within it, and
    /// not the same profile.
    ///
    /// ```
    /// use caliper_contracts::profile::Profile;
    ///
    /// let label = |l: &str| Profile::parse_label(l).unwrap();
    /// assert!(label("L2").below(&label("L2-latent")));
    /// assert!(label("L2").below(&label("L3")));
    /// assert!(!label("L3").below(&label("L2-latent")));
    /// assert!(!label("L2-latent").below(&label("L3")));
    /// assert!(!label("L3").below(&label("L3")));
    /// ```
    pub fn below(
        &self,
        other: &Profile,
    ) -> bool {
        self.within(other) && self != other
    }

    /// Whether each of the profile's extensions has the level it requires
    /// ([`Extension::requires`]): `L2-latent` does, `L1-latent` doesn't.
    ///
    /// ```
    /// use caliper_contracts::profile::Profile;
    ///
    /// assert!(
    ///     Profile::parse_label("L2-latent")
    ///         .unwrap()
    ///         .keeps_requirements()
    /// );
    /// assert!(
    ///     !Profile::parse_label("L1-latent")
    ///         .unwrap()
    ///         .keeps_requirements()
    /// );
    /// ```
    pub fn keeps_requirements(&self) -> bool {
        self.extensions.iter().all(|e| e.requires() <= self.level)
    }

    /// The profiles immediately below this one (`spec/levels.md`): the one
    /// with each of its extensions dropped, one at a time, in the spec's
    /// order of extensions; then the one a level lower with all of its
    /// extensions, where they still have the level they require.
    ///
    /// ```
    /// use caliper_contracts::profile::Profile;
    ///
    /// let below = |l: &str| -> Vec<String> {
    ///     Profile::parse_label(l)
    ///         .unwrap()
    ///         .immediately_below()
    ///         .iter()
    ///         .map(Profile::label)
    ///         .collect()
    /// };
    /// assert_eq!(below("L5-latent"), ["L5", "L4-latent"]);
    /// assert_eq!(below("L2-latent"), ["L2"]);
    /// assert_eq!(below("L3"), ["L2"]);
    /// assert!(below("L0").is_empty());
    /// ```
    pub fn immediately_below(&self) -> Vec<Profile> {
        let mut out: Vec<Profile> = self
            .extensions
            .iter()
            .map(|dropped| Profile::new(self.level, self.extensions().filter(|e| e != dropped)))
            .collect();
        if let Some(lower) = Level::ALL.into_iter().rev().find(|l| *l < self.level) {
            let lower = Profile::new(lower, self.extensions());
            if lower.keeps_requirements() {
                out.push(lower);
            }
        }
        out
    }

    /// The profile's label: its level, then each extension in the spec's order,
    /// joined by `-`.
    pub fn label(&self) -> String {
        let mut label = self.level.to_string();
        for e in &self.extensions {
            label.push('-');
            label.push_str(e.name());
        }
        label
    }

    /// Parses a label, such as `L2` or `L5-latent`. Extensions must be in the
    /// spec's order, each once.
    pub fn parse_label(text: &str) -> Option<Profile> {
        let mut parts = text.split('-');
        let level = Level::parse(parts.next()?)?;
        let mut extensions = Vec::new();
        for part in parts {
            let e = Extension::parse(part)?;
            if extensions.last().is_some_and(|last| *last >= e) {
                return None;
            }
            extensions.push(e);
        }
        Some(Profile::new(level, extensions))
    }
}

impl fmt::Display for Profile {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        f.write_str(&self.label())
    }
}

/// A part of what an implementation gives that it promises is the reference's.
///
/// ```
/// use caliper_contracts::profile::Guarantee;
///
/// assert_eq!(Guarantee::Diagnostics.name(), "diagnostics");
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Guarantee {
    /// Its reports are the reference reports.
    Diagnostics,
    /// Its pruned template is the one the cover rule gives.
    Pruning,
}

impl Guarantee {
    /// The guarantee's name.
    pub fn name(self) -> &'static str {
        match self {
            Guarantee::Diagnostics => "diagnostics",
            Guarantee::Pruning => "pruning",
        }
    }
}

impl fmt::Display for Guarantee {
    fn fmt(
        &self,
        f: &mut fmt::Formatter<'_>,
    ) -> fmt::Result {
        f.write_str(self.name())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn labels_round_trip() {
        for level in Level::ALL {
            let p = Profile::of_level(level);
            assert_eq!(Profile::parse_label(&p.label()), Some(p));
            let q = Profile::new(level, [Extension::Latent, Extension::Monomial]);
            assert_eq!(q.label(), format!("{level}-monomial-latent"));
            assert_eq!(Profile::parse_label(&q.label()), Some(q));
        }
    }

    #[test]
    fn labels_out_of_order_are_refused() {
        assert_eq!(Profile::parse_label("L2-latent-monomial"), None);
        assert_eq!(Profile::parse_label("L2-latent-latent"), None);
        assert_eq!(Profile::parse_label("L9"), None);
        assert_eq!(Profile::parse_label("L2-x"), None);
    }

    /// Every profile that keeps its extensions' requirements.
    fn every_profile() -> Vec<Profile> {
        let mut out = Vec::new();
        for level in Level::ALL {
            for bits in 0..1u32 << Extension::ALL.len() {
                let p = Profile::new(
                    level,
                    Extension::ALL
                        .into_iter()
                        .enumerate()
                        .filter(|(i, _)| bits & (1 << i) != 0)
                        .map(|(_, e)| e),
                );
                if p.keeps_requirements() {
                    out.push(p);
                }
            }
        }
        out
    }

    /// The law, checked on every profile: the profiles immediately below a
    /// profile keep their requirements and are below it, and every profile
    /// below it is within one of them, so that being below is reaching it by
    /// steps immediately below.
    #[test]
    fn immediately_below_steps_through_below() {
        let all = every_profile();
        assert!(all.len() > Level::ALL.len());
        for p in &all {
            let steps = p.immediately_below();
            for q in &steps {
                assert!(q.keeps_requirements() && q.below(p), "{q} from {p}");
            }
            for q in all.iter().filter(|q| q.below(p)) {
                assert!(steps.iter().any(|s| q.within(s)), "{q} below {p}");
            }
            // No step is below another: each is immediately below.
            for a in &steps {
                assert!(!steps.iter().any(|b| a.below(b)), "{a} from {p}");
            }
        }
    }

    #[test]
    fn within_is_cumulative() {
        let l2 = Profile::of_level(Level::L2);
        assert!(Profile::of_level(Level::L0).within(&l2));
        assert!(!Profile::of_level(Level::L3).within(&l2));
        assert!(!Profile::new(Level::L2, [Extension::Latent]).within(&l2));
    }
}
