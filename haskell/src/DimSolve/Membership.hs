{- |
Module      : DimSolve.Membership
Description : Memberships: a class, and a range in that class

A __membership__ says which values a parameter, a variable, a sym or a dim may
take (@spec/format.md@, Membership): a class, its domain and possibly a
residue class, and a range in that class, its limits. Together they make a
stride-interval (#6).

"DimSolve.Syntax" reads a membership as it is written. 'fromWritten' checks its
form, the resolve stage's @membership_form@, and gives a 'Membership', in which
a broken form can't be represented: one lower limit at most, a residue class
only on the integers, and a remainder always in range.

>>> let written = Written "int" (Just 1) Nothing Nothing Nothing (Just 32) (Just 2) Nothing
>>> let m = either (error . show) id (fromWritten InForSome written)
>>> filter (member m) [0 .. 100]
[2 % 1,34 % 1,66 % 1,98 % 1]
-}
module DimSolve.Membership (
    -- * Memberships
    Membership (..),
    Domain (..),
    Limit (..),
    Residue,
    residueModulus,
    residueRemainder,
    mkResidue,
    member,
    dimMembership,

    -- * As written
    Written (..),
    Owner (..),
    fromWritten,
    toWritten,
) where

import Data.Maybe (catMaybes, fromMaybe, isJust, isNothing)
import Data.Ratio (denominator, numerator)
import Data.Text (Text)

-- | A membership's domain.
data Domain
    = -- | ℤ: @int@.
      Integers
    | -- | ℚ: @rat@.
      Rationals
    deriving stock (Eq, Ord, Show, Enum, Bounded)

-- | A limit of a range.
data Limit
    = -- | The limit is a member: @ge@ or @le@.
      Inclusive Rational
    | -- | The limit is not a member: @gt@ or @lt@.
      Exclusive Rational
    deriving stock (Eq, Show)

{- | A residue class of the integers: those congruent to the remainder, modulo
the modulus. The modulus is at least 1, and the remainder is in [0, modulus).
-}
data Residue = Residue Integer Integer
    deriving stock (Eq, Show)

-- | The modulus: @mod@.
residueModulus :: Residue -> Integer
residueModulus (Residue m _) = m

-- | The remainder: @rem@.
residueRemainder :: Residue -> Integer
residueRemainder (Residue _ r) = r

{- | A residue class, if the modulus is at least 1 and the remainder is in
[0, modulus).

>>> map (uncurry mkResidue) [(32, 2), (1, 0), (0, 0), (4, 4), (4, -1)]
[Just (Residue 32 2),Just (Residue 1 0),Nothing,Nothing,Nothing]
-}
mkResidue :: Integer -> Integer -> Maybe Residue
mkResidue m r
    | m >= 1 && 0 <= r && r < m = Just (Residue m r)
    | otherwise = Nothing

-- | A membership.
data Membership = Membership
    { membershipDomain :: Domain
    -- ^ The domain.
    , membershipResidue :: Maybe Residue
    -- ^ The residue class, only ever on 'Integers'.
    , membershipLower :: Maybe Limit
    -- ^ The lower limit, if any.
    , membershipUpper :: Maybe Limit
    -- ^ The upper limit, if any.
    , membershipLatent :: Bool
    -- ^ Whether the variable is latent (#5). Only a variable's can be.
    }
    deriving stock (Eq, Show)

{- | Whether a value is a member.

>>> map (member dimMembership) [0, 1, 3/2, 7]
[False,True,False,True]
-}
member :: Membership -> Rational -> Bool
member (Membership d res lo hi _) q = inDomain && inResidue && above lo && below hi
  where
    integral = denominator q == 1
    inDomain = d == Rationals || integral
    inResidue = case res of
        Nothing -> True
        Just (Residue m r) -> integral && (numerator q - r) `mod` m == 0
    above = \case
        Nothing -> True
        Just (Inclusive a) -> q >= a
        Just (Exclusive a) -> q > a
    below = \case
        Nothing -> True
        Just (Inclusive a) -> q <= a
        Just (Exclusive a) -> q < a

-- | The implicit membership of every dim position: ℤ ∩ [1, ∞).
dimMembership :: Membership
dimMembership = Membership Integers Nothing (Just (Inclusive 1)) Nothing False

-- | A membership as written, each key's value as read.
data Written = Written
    { writtenDomain :: Text
    -- ^ @domain@.
    , writtenGe :: Maybe Rational
    -- ^ @ge@.
    , writtenGt :: Maybe Rational
    -- ^ @gt@.
    , writtenLe :: Maybe Rational
    -- ^ @le@.
    , writtenLt :: Maybe Rational
    -- ^ @lt@.
    , writtenMod :: Maybe Rational
    -- ^ @mod@.
    , writtenRem :: Maybe Rational
    -- ^ @rem@.
    , writtenLatent :: Maybe Bool
    -- ^ @latent@.
    }
    deriving stock (Eq, Show)

-- | What a membership belongs to, which decides whether it may be latent.
data Owner
    = -- | A parameter.
      InParams
    | -- | A variable: the only owner that may be latent.
      InForSome
    | -- | A sym.
      InLet
    deriving stock (Eq, Show, Enum, Bounded)

{- | Checks a membership's form. Gives the keys that break it, each once, in the
order of @spec/format.md@'s membership table:

* @domain@, if it is not @int@ or @rat@; the rules of @mod@ and @rem@ are then
  not checked;
* @gt@, if @ge@ is also given; @lt@, if @le@ is also given;
* @mod@, if the domain is @rat@, or it is not an integer ≥ 1;
* @rem@, if the domain is @rat@, or there is no @mod@, or it is not an integer,
  or, when @mod@ is well formed, it is not in [0, @mod@);
* @latent@, if the owner is not 'InForSome'.

>>> let both = Just 0
>>> fromWritten InLet (Written "rat" both both Nothing Nothing (Just 2) Nothing (Just False))
Left ["gt","mod","latent"]
-}
fromWritten :: Owner -> Written -> Either [Text] Membership
fromWritten owner (Written d ge gt le lt md rm lat) = case problems of
    [] -> Right (Membership domain residue lower upper (lat == Just True))
    _ -> Left problems
  where
    domainOf = case d of
        "int" -> Just Integers
        "rat" -> Just Rationals
        _ -> Nothing
    domain = fromMaybe Integers domainOf
    problems =
        catMaybes
            [ "domain" `when'` isNothing domainOf
            , "gt" `when'` (isJust ge && isJust gt)
            , "lt" `when'` (isJust le && isJust lt)
            , "mod" `when'` (isJust domainOf && isJust md && modBroken)
            , "rem" `when'` (isJust domainOf && isJust rm && remBroken)
            , "latent" `when'` (isJust lat && owner /= InForSome)
            ]
    when' k c = if c then Just k else Nothing
    modBroken = domainOf == Just Rationals || isNothing modulus
    modulus = md >>= integer >>= \m -> if m >= 1 then Just m else Nothing
    remBroken = case (domainOf, md, rm >>= integer) of
        (Just Rationals, _, _) -> True
        (_, Nothing, _) -> True
        (_, _, Nothing) -> True
        (_, _, Just r) -> case modulus of
            Just m -> r < 0 || r >= m
            Nothing -> False
    residue = do
        m <- modulus
        mkResidue m (fromMaybe 0 (rm >>= integer))
    lower = (Inclusive <$> ge) `orElse` (Exclusive <$> gt)
    upper = (Inclusive <$> le) `orElse` (Exclusive <$> lt)
    orElse a b = maybe b Just a
    integer q = if denominator q == 1 then Just (numerator q) else Nothing

{- | Writes a membership as a form 'fromWritten' reads back: a residue class
with its @rem@ only when it is not 0.
-}
toWritten :: Membership -> Written
toWritten (Membership d res lo hi lat) =
    Written
        { writtenDomain = case d of
            Integers -> "int"
            Rationals -> "rat"
        , writtenGe = inclusive lo
        , writtenGt = exclusive lo
        , writtenLe = inclusive hi
        , writtenLt = exclusive hi
        , writtenMod = fromInteger . residueModulus <$> res
        , writtenRem = fromInteger <$> (res >>= nonZero . residueRemainder)
        , writtenLatent = if lat then Just True else Nothing
        }
  where
    nonZero r = if r == 0 then Nothing else Just r
    inclusive = \case
        Just (Inclusive a) -> Just a
        _ -> Nothing
    exclusive = \case
        Just (Exclusive a) -> Just a
        _ -> Nothing
