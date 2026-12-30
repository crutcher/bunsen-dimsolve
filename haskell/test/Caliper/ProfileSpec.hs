{-# OPTIONS_GHC -Wno-orphans #-}

-- | Tests of "Caliper.Profile".
module Caliper.ProfileSpec (tests) where

import Caliper.Profile
import Data.Set qualified as Set
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (
    Arbitrary (..),
    Gen,
    Property,
    arbitraryBoundedEnum,
    checkCoverage,
    chooseEnum,
    cover,
    forAll,
    sublistOf,
    testProperty,
    (===),
    (==>),
 )

instance Arbitrary Level where
    arbitrary = arbitraryBoundedEnum
    shrink l = takeWhile (< l) [minBound .. maxBound]

instance Arbitrary Extension where
    arbitrary = arbitraryBoundedEnum

{- | Any valid profile: a level and extensions, with the level raised to what the
extensions need. It shrinks towards lower levels and fewer extensions.
-}
instance Arbitrary Profile where
    arbitrary = raised <$> arbitrary <*> sublistOf [minBound .. maxBound]
    shrink p =
        [ raised l es
        | (l, es) <- shrink (profileLevel p, Set.toList (profileExtensions p))
        ]

{- | The profile of a level and extensions, with the level raised to what the
extensions need, so that it is always valid.
-}
raised :: Level -> [Extension] -> Profile
raised l es = either (error . show) id (mkProfile (maximum (l : map extensionRequires es)) es)

{- | Any profile that the given profile covers. A law with a 'covers'
precondition draws from this, so that QuickCheck discards nothing.
-}
coveredBy :: Profile -> Gen Profile
coveredBy p =
    raised
        <$> chooseEnum (minBound, profileLevel p)
        <*> sublistOf (Set.toList (profileExtensions p))

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "Caliper.Profile"
        [ testGroup
            "names"
            [ testProperty "parseLevel inverts levelName" $ \l ->
                parseLevel (levelName l) === Just l
            , testProperty "parseExtension inverts extensionName" $ \e ->
                parseExtension (extensionName e) === Just e
            , testCase "the format's names" $ do
                map levelName [minBound .. maxBound] @?= ["L0", "L1", "L2", "L3", "L4", "L5"]
                map extensionName [minBound .. maxBound]
                    @?= ["monomial", "latent", "propagate", "symbolic"]
            , testCase "unknown names" $ do
                parseLevel "l1" @?= Nothing
                parseExtension "Latent" @?= Nothing
            ]
        , testGroup
            "mkProfile"
            [ testCase "the requirements of spec/levels.md" $
                map extensionRequires [minBound .. maxBound] @?= [L2, L2, L1, L2]
            , testProperty "accepts exactly the extensions its level allows" mkProfileAccepts
            , testCase "reports the first refused extension" $
                mkProfile L0 [Symbolic, Propagate] @?= Left (ExtensionNeedsLevel Propagate L1)
            ]
        , testGroup
            "covers is a partial order"
            [ testProperty "reflexive" $ \p -> p `covers` p
            , testProperty "antisymmetric" $ \p q ->
                p /= q ==> not (p `covers` q && q `covers` p)
            , testProperty "transitive" $ \p ->
                forAll (coveredBy p) $ \q ->
                    forAll (coveredBy q) $ \r -> p `covers` r
            , testProperty "coveredBy gives only covered profiles" $ \p ->
                forAll (coveredBy p) (p `covers`)
            , testProperty "levels are cumulative" $ \a b ->
                level a `covers` level b === (b <= a)
            ]
        , testGroup
            "the join"
            [ testProperty "covers both sides" $ \p q ->
                (p <> q) `covers` p && (p <> q) `covers` q
            , testProperty "is the least profile that covers both" $ \r ->
                forAll (coveredBy r) $ \p ->
                    forAll (coveredBy r) $ \q -> r `covers` (p <> q)
            , testProperty "is associative" $ \p q r -> (p <> q) <> r === p <> (q <> (r :: Profile))
            , testProperty "is commutative" $ \p q -> p <> q === (q <> p :: Profile)
            , testProperty "is idempotent" $ \p -> p <> p === (p :: Profile)
            , testProperty "has mempty as its identity" $ \p -> p <> mempty === (p :: Profile)
            ]
        , testGroup
            "immediatelyBelow"
            [ testProperty "gives profiles below, not the profile itself" $ \p ->
                all (\q -> p `covers` q && q /= p) (immediatelyBelow p)
            , testProperty "covers every profile below, through one of them" . checkCoverage $ \p ->
                forAll (coveredBy p) $ \r ->
                    cover 20 (r /= p) "strictly below" $
                        r == p || any (`covers` r) (immediatelyBelow p)
            , testProperty "has no profile strictly between" $ \p ->
                and
                    [ not (p `covers` r && r `covers` q)
                    | q <- immediatelyBelow p
                    , r <- allProfiles
                    , r /= p
                    , r /= q
                    ]
            , testCase "the examples of spec/levels.md" $ do
                immediatelyBelow (raised L5 [Latent]) @?= [level L5, raised L4 [Latent]]
                immediatelyBelow (raised L2 [Latent]) @?= [level L2]
                immediatelyBelow (level L0) @?= []
            ]
        ]

-- | Every profile.
allProfiles :: [Profile]
allProfiles =
    Set.toList
        (Set.fromList [raised l es | l <- [minBound .. maxBound], es <- subsets [minBound .. maxBound]])
  where
    subsets = foldr (\x acc -> acc <> map (x :) acc) [[]]

{- | 'mkProfile' accepts a level and extensions exactly when the level is at
least what each extension needs, and keeps both as given. Both outcomes must
occur in at least a fifth of the cases.
-}
mkProfileAccepts :: Level -> [Extension] -> Property
mkProfileAccepts l es =
    checkCoverage
        . cover 20 allowed "accepted"
        . cover 20 (not allowed) "refused"
        $ case mkProfile l es of
            Right p ->
                allowed
                    && profileLevel p == l
                    && profileExtensions p == Set.fromList es
            Left (ExtensionNeedsLevel e need) ->
                not allowed && e `elem` es && need == extensionRequires e && need > l
  where
    allowed = all ((<= l) . extensionRequires) es
