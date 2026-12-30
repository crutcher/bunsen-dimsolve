{- |
Module      : Caliper.Profile
Description : Language levels, extensions, and profiles

An implementation's __profile__ is the language level it implements, plus the
extensions it adds (@spec/levels.md@). Levels are cumulative. An extension is a
named capability outside the series of levels, and needs at least some level.

A profile is also how a requirement is stated: the profile a case needs. A
profile 'covers' a requirement when it implements everything the requirement
names.

>>> let p = either (error . show) id (mkProfile L2 [Latent])
>>> p `covers` level L1
True
>>> p `covers` level L3
False
-}
module Caliper.Profile (
    -- * Levels
    Level (..),
    levelName,
    parseLevel,

    -- * Extensions
    Extension (..),
    extensionName,
    parseExtension,
    extensionRequires,

    -- * Profiles
    Profile,
    profileLevel,
    profileExtensions,
    mkProfile,
    level,
    extension,
    ProfileError (..),
    covers,
    immediatelyBelow,

    -- * Guarantees
    Guarantee (..),
    guaranteeName,
    parseGuarantee,
) where

import Data.Set (Set)
import Data.Set qualified as Set

{- | A language level (@spec/levels.md@). Levels are cumulative, so their
order is the order of inclusion: 'L1' implements everything 'L0' does.
-}
data Level
    = -- | Ground evaluation: forward evaluation and checks, with no inversion.
      L0
    | -- | Triangular inversion: one unknown per equation.
      L1
    | -- | Simultaneous affine systems.
      L2
    | -- | Quasi-affine: @$div@, @$mod@, @$floor@ and @$ceil@ by bound constants.
      L3
    | -- | Piecewise quasi-affine: @$min@, @$max@, @$abs@ and @$if@.
      L4
    | -- | Powers: @e ^ k@ and @c ^ e@.
      L5
    deriving stock (Eq, Ord, Show, Enum, Bounded)

{- | The name of a level, as the format writes it.

>>> levelName L3
"L3"
-}
levelName :: Level -> String
levelName = show

{- | Reads a level from its name. This is the inverse of 'levelName'.

>>> parseLevel "L2"
Just L2
>>> parseLevel "L9"
Nothing
-}
parseLevel :: String -> Maybe Level
parseLevel s = lookup s [(levelName l, l) | l <- [minBound .. maxBound]]

{- | An extension (@spec/levels.md@, Extensions): a capability outside the
series of levels.
-}
data Extension
    = -- | Simultaneous systems of pure products, quotients and constant powers.
      Monomial
    | -- | Latent variables: non-escape, and existence projection.
      Latent
    | -- | Stride-interval propagation over what the accepted shapes leave undetermined.
      Propagate
    | -- | Given shapes that are expressions: affine unification.
      Symbolic
    deriving stock (Eq, Ord, Show, Enum, Bounded)

{- | The name of an extension, as the format writes it.

>>> extensionName Latent
"latent"
-}
extensionName :: Extension -> String
extensionName = \case
    Monomial -> "monomial"
    Latent -> "latent"
    Propagate -> "propagate"
    Symbolic -> "symbolic"

{- | Reads an extension from its name. This is the inverse of 'extensionName'.

>>> parseExtension "propagate"
Just Propagate
-}
parseExtension :: String -> Maybe Extension
parseExtension s = lookup s [(extensionName e, e) | e <- [minBound .. maxBound]]

{- | The least level an extension needs.

>>> extensionRequires Propagate
L1
-}
extensionRequires :: Extension -> Level
extensionRequires = \case
    Monomial -> L2
    Latent -> L2
    Propagate -> L1
    Symbolic -> L2

{- | A level and a set of extensions, where the level is at least what each
extension needs.

The invariant is kept by the constructors: 'mkProfile', 'level', and '<>'.
The data constructor is not exported.
-}
data Profile = Profile
    { profileLevel :: Level
    -- ^ The level.
    , profileExtensions :: Set Extension
    -- ^ The extensions.
    }
    deriving stock (Eq, Ord, Show)

-- | Why 'mkProfile' refused a level and extensions.
data ProfileError
    = {- | The extension needs at least the given level, which is higher than
      the profile's.
      -}
      ExtensionNeedsLevel Extension Level
    deriving stock (Eq, Show)

{- | Makes a profile from a level and extensions.

==== __Errors__

Refuses an extension whose required level is above the given level, with
'ExtensionNeedsLevel'. When several are refused, the first in 'Extension' order
is reported.

>>> mkProfile L1 [Propagate]
Right (Profile {profileLevel = L1, profileExtensions = fromList [Propagate]})
>>> mkProfile L1 [Latent]
Left (ExtensionNeedsLevel Latent L2)
-}
mkProfile :: Level -> [Extension] -> Either ProfileError Profile
mkProfile l es = case [e | e <- Set.toAscList set, extensionRequires e > l] of
    e : _ -> Left (ExtensionNeedsLevel e (extensionRequires e))
    [] -> Right (Profile l set)
  where
    set = Set.fromList es

{- | The profile of a level with no extensions.

>>> profileLevel (level L4)
L4
-}
level :: Level -> Profile
level l = Profile l Set.empty

{- | The least profile with an extension: the level it needs, and it alone.

>>> extension Latent
Profile {profileLevel = L2, profileExtensions = fromList [Latent]}
-}
extension :: Extension -> Profile
extension e = Profile (extensionRequires e) (Set.singleton e)

{- | Whether the first profile implements everything the second names: its
level and every one of its extensions.
-}
covers :: Profile -> Profile -> Bool
covers p q =
    profileLevel q <= profileLevel p
        && profileExtensions q `Set.isSubsetOf` profileExtensions p

{- | The profiles immediately below a profile (@spec/levels.md@): each with
one of its extensions dropped, in 'Extension' order, then the one a level
lower with all its extensions, where they still have the level they need.
Every profile below it, and not it, is at or below one of them.

>>> let p l es = either (error . show) id (mkProfile l es)
>>> immediatelyBelow (p L5 [Latent]) == [p L5 [], p L4 [Latent]]
True
>>> immediatelyBelow (p L2 [Latent]) == [level L2]
True
>>> immediatelyBelow (level L0)
[]
-}
immediatelyBelow :: Profile -> [Profile]
immediatelyBelow (Profile l es) =
    [Profile l (Set.delete e es) | e <- Set.toAscList es]
        <> [ Profile l' es
           | l /= minBound
           , let l' = pred l
           , all ((<= l') . extensionRequires) (Set.toList es)
           ]

-- | The join: the least profile that covers both.
instance Semigroup Profile where
    Profile l1 e1 <> Profile l2 e2 = Profile (max l1 l2) (Set.union e1 e2)

-- | The empty requirement: 'L0', with no extensions.
instance Monoid Profile where
    mempty = level L0

{- | A guarantee an implementation makes, as part of its profile: a part of
what it gives that is the reference's (@spec/stages.md@, Outcomes and
reports). Conformance compares that part only under it. Outcomes need none:
they are always compared.
-}
data Guarantee
    = -- | Its reports are the reference reports.
      DiagnosticsGuarantee
    | -- | Its pruned template is the one the cover rule gives.
      PruningGuarantee
    | {- | Its tree, its system and its reference determination are the
      reference's, and its resolve and determine run from the files
      that hold them (@spec/format.md@, Checking the corpus).
      -}
      StagesGuarantee
    deriving stock (Eq, Ord, Show, Enum, Bounded)

{- | The name of a guarantee, as @conformance/README.md@ writes it.

>>> map guaranteeName [minBound ..]
["diagnostics","pruning","stages"]
-}
guaranteeName :: Guarantee -> String
guaranteeName = \case
    DiagnosticsGuarantee -> "diagnostics"
    PruningGuarantee -> "pruning"
    StagesGuarantee -> "stages"

{- | Reads a guarantee from its name. This is the inverse of 'guaranteeName'.

>>> parseGuarantee "pruning"
Just PruningGuarantee
-}
parseGuarantee :: String -> Maybe Guarantee
parseGuarantee s = lookup s [(guaranteeName g, g) | g <- [minBound .. maxBound]]
