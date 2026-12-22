{- |
Module      : DimSolve.Membership
Description : Memberships: a class, and a range in that class

A __membership__ says which values a parameter, a variable, a sym or a dim may
take (@spec/format.md@, Membership): a class, its domain and possibly a
residue class, and a range in that class, its limits, less an excluded value.
Together they make a stride-interval (#6).

A __named class__, such as @int_ge_1@, is short for a domain and some keys
('namedClasses'). 'fromWritten' expands it, so a 'Membership' never holds a
name, and 'resugar' gives a name back for printing.

"DimSolve.Syntax" reads a membership as it is written. 'fromWritten' checks its
form, the resolve stage's @membership_form@, and gives a 'Membership', in which
a broken form can't be represented: one lower limit at most, a residue class
only on the integers, and a remainder always in range.

>>> let written = (onlyDomain "int"){writtenGe = Just 1, writtenMod = Just 32, writtenRem = Just 2}
>>> let m = either (error . show) id (fromWritten InForSome written)
>>> filter (member m) [0 .. 100]
[2 % 1,34 % 1,66 % 1,98 % 1]
>>> fromWritten InParams (onlyDomain "int_ne_0") >>= \n -> pure (filter (member n) [-1, 0, 1])
Right [(-1) % 1,1 % 1]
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
    within,
    dimMembership,

    -- * As written
    Written (..),
    onlyDomain,
    Owner (..),
    fromWritten,
    toWritten,

    -- * Named classes
    namedClasses,
    resugar,
) where

import Control.Applicative ((<|>))
import Data.List (nub, sortOn)
import Data.Maybe (catMaybes, fromMaybe, isJust, isNothing, listToMaybe)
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
    , membershipExcluded :: Maybe Rational
    -- ^ The excluded value, if any: @ne@.
    , membershipLatent :: Bool
    -- ^ Whether the variable is latent (#5). Only a variable's can be.
    }
    deriving stock (Eq, Show)

{- | Whether a value is a member.

>>> map (member dimMembership) [0, 1, 3/2, 7]
[False,True,False,True]
-}
member :: Membership -> Rational -> Bool
member (Membership d res lo hi ex _) q = inDomain && inResidue && above lo && below hi && ex /= Just q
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

{- | Whether the first membership lies within the second, key by key
(@spec/stages.md@, Pruning): the first is on the integers if the second is,
its limits are as tight or tighter, it has no member that the second excludes,
and its residue class refines the second's. Every member of the first is then a
member of the second. The test is not complete: @{int, gt: 0}@ does not lie
within @{int, ge: 1}@ key by key, though the two hold the same values.

>>> let m d lo ex = Membership d Nothing lo Nothing ex False
>>> within dimMembership (m Rationals Nothing (Just 0))
True
>>> within (m Integers (Just (Exclusive 0)) Nothing) dimMembership
False
-}
within :: Membership -> Membership -> Bool
within a b = domain && lower && upper && excluded && residue
  where
    domain = membershipDomain b == Rationals || membershipDomain a == Integers
    lower = tighter (>) (membershipLower a) (membershipLower b)
    upper = tighter (<) (membershipUpper a) (membershipUpper b)
    -- Whether limit p is as tight as limit q, where @beyond@ is strictly tighter.
    tighter beyond p q = case (p, q) of
        (_, Nothing) -> True
        (Nothing, Just _) -> False
        (Just (Inclusive x), Just (Inclusive y)) -> x == y || beyond x y
        (Just (Exclusive x), Just (Inclusive y)) -> x == y || beyond x y
        (Just (Exclusive x), Just (Exclusive y)) -> x == y || beyond x y
        (Just (Inclusive x), Just (Exclusive y)) -> beyond x y
    excluded = maybe True (not . member a) (membershipExcluded b)
    residue = case (membershipResidue a, membershipResidue b) of
        (_, Nothing) -> True
        (Just (Residue m' r'), Just (Residue m r)) -> m' `mod` m == 0 && (r' - r) `mod` m == 0
        (Nothing, Just _) -> False

-- | The implicit membership of every dim position: ℤ ∩ [1, ∞).
dimMembership :: Membership
dimMembership = Membership Integers Nothing (Just (Inclusive 1)) Nothing Nothing False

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
    , writtenNe :: Maybe Rational
    -- ^ @ne@.
    , writtenMod :: Maybe Rational
    -- ^ @mod@.
    , writtenRem :: Maybe Rational
    -- ^ @rem@.
    , writtenLatent :: Maybe Bool
    -- ^ @latent@.
    }
    deriving stock (Eq, Show)

-- | A membership written with its domain alone.
onlyDomain :: Text -> Written
onlyDomain d = Written d Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing

-- | What a membership belongs to, which decides whether it may be latent.
data Owner
    = -- | A parameter.
      InParams
    | -- | A variable: the only owner that may be latent.
      InForSome
    | -- | A sym.
      InLet
    | -- | A declared requirement, of @requires@.
      InRequires
    deriving stock (Eq, Show, Enum, Bounded)

{- | Checks a membership's form, after expanding a named class. Gives the keys
that break it, each once, in the order of @spec/format.md@'s membership table:

* @domain@, if it is not @int@, @rat@ or a named class; the rules of @mod@ and
  @rem@ are then not checked;
* a key that the named class sets, or that key's pair, if it is written beside
  the class;
* @gt@, if @ge@ is also given; @lt@, if @le@ is also given;
* @mod@, if the domain is @rat@, or it is not an integer ≥ 1;
* @rem@, if the domain is @rat@, or there is no @mod@, or it is not an integer,
  or, when @mod@ is well formed, it is not in [0, @mod@);
* @latent@, if the owner is not 'InForSome'.

>>> let both = Just 0
>>> fromWritten InLet ((onlyDomain "rat"){writtenGe = both, writtenGt = both, writtenMod = Just 2, writtenLatent = Just False})
Left ["gt","mod","latent"]
>>> fromWritten InParams ((onlyDomain "int_ge_1"){writtenGt = Just 3, writtenLe = Just 9})
Left ["gt"]
-}
fromWritten :: Owner -> Written -> Either [Text] Membership
fromWritten owner w = case problems of
    [] -> Right (Membership domain residue lower upper ne (lat == Just True))
    _ -> Left problems
  where
    (clashes, Written d ge gt le lt ne md rm lat) = expand w
    domainOf = case d of
        "int" -> Just Integers
        "rat" -> Just Rationals
        _ -> Nothing
    domain = fromMaybe Integers domainOf
    problems =
        sortOn keyIndex . nub $
            clashes
                <> catMaybes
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
    keyIndex k = length (takeWhile (/= k) keyOrder)

-- | The keys of a membership, in the order of @spec/format.md@'s table.
keyOrder :: [Text]
keyOrder = ["domain", "ge", "gt", "le", "lt", "ne", "mod", "rem", "latent"]

{- | The named classes, in the order of @spec/format.md@'s table: each name, and
what it is short for.

>>> map fst namedClasses
["int_ge_1","int_ge_0","int_ne_0","rat_gt_0","rat_ge_0","rat_ne_0"]
-}
namedClasses :: [(Text, Written)]
namedClasses =
    [ ("int_ge_1", (onlyDomain "int"){writtenGe = Just 1})
    , ("int_ge_0", (onlyDomain "int"){writtenGe = Just 0})
    , ("int_ne_0", (onlyDomain "int"){writtenNe = Just 0})
    , ("rat_gt_0", (onlyDomain "rat"){writtenGt = Just 0})
    , ("rat_ge_0", (onlyDomain "rat"){writtenGe = Just 0})
    , ("rat_ne_0", (onlyDomain "rat"){writtenNe = Just 0})
    ]

{- | Each group of keys that may not be written twice: a class that sets one key
of a group may not have any key of that group written beside it.
-}
keyGroups :: [[(Text, Written -> Maybe Rational)]]
keyGroups =
    [ [("ge", writtenGe), ("gt", writtenGt)]
    , [("le", writtenLe), ("lt", writtenLt)]
    , [("ne", writtenNe)]
    ]

{- | Expands a named class: the keys written beside it that clash with it, and
the membership it stands for, with the other keys kept.
-}
expand :: Written -> ([Text], Written)
expand w = case lookup (writtenDomain w) namedClasses of
    Nothing -> ([], w)
    Just c ->
        ( [ k
          | grp <- keyGroups
          , any (isJust . ($ c) . snd) grp
          , (k, f) <- grp
          , isJust (f w)
          ]
        , w
            { writtenDomain = writtenDomain c
            , writtenGe = writtenGe w <|> writtenGe c
            , writtenGt = writtenGt w <|> writtenGt c
            , writtenLe = writtenLe w <|> writtenLe c
            , writtenLt = writtenLt w <|> writtenLt c
            , writtenNe = writtenNe w <|> writtenNe c
            }
        )

{- | Writes a membership with a named class where one fits, for a reader: the
first class in 'namedClasses' whose domain and keys the membership holds, with
its other keys beside it. Expanding it gives back the same membership.

>>> resugar ((onlyDomain "int"){writtenGe = Just 1, writtenLe = Just 64})
Written {writtenDomain = "int_ge_1", writtenGe = Nothing, writtenGt = Nothing, writtenLe = Just (64 % 1), writtenLt = Nothing, writtenNe = Nothing, writtenMod = Nothing, writtenRem = Nothing, writtenLatent = Nothing}
>>> writtenDomain (resugar ((onlyDomain "rat"){writtenGe = Just 2}))
"rat"
-}
resugar :: Written -> Written
resugar w = fromMaybe w (listToMaybe [named n c | (n, c) <- namedClasses, fits c])
  where
    numbers = [writtenGe, writtenGt, writtenLe, writtenLt, writtenNe]
    fits c = writtenDomain c == writtenDomain w && and [maybe True ((== f w) . Just) (f c) | f <- numbers]
    named n c =
        w
            { writtenDomain = n
            , writtenGe = unlessSet writtenGe
            , writtenGt = unlessSet writtenGt
            , writtenLe = unlessSet writtenLe
            , writtenLt = unlessSet writtenLt
            , writtenNe = unlessSet writtenNe
            }
      where
        unlessSet f = if isJust (f c) then Nothing else f w

{- | Writes a membership as a form 'fromWritten' reads back: a residue class
with its @rem@ only when it is not 0.
-}
toWritten :: Membership -> Written
toWritten (Membership d res lo hi ex lat) =
    Written
        { writtenDomain = case d of
            Integers -> "int"
            Rationals -> "rat"
        , writtenGe = inclusive lo
        , writtenGt = exclusive lo
        , writtenLe = inclusive hi
        , writtenLt = exclusive hi
        , writtenNe = ex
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
