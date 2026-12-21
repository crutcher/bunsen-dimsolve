{-# OPTIONS_GHC -Wno-orphans #-}

-- | Tests of "DimSolve.Profile".
module DimSolve.ProfileSpec (tests) where

import Data.List (subsequences)
import Data.Set qualified as Set
import DimSolve.Profile
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, testCase, (@?=))
import Test.Tasty.QuickCheck (Arbitrary (..), arbitraryBoundedEnum, testProperty)

instance Arbitrary Level where
    arbitrary = arbitraryBoundedEnum

instance Arbitrary Extension where
    arbitrary = arbitraryBoundedEnum

levels :: [Level]
levels = [minBound .. maxBound]

-- | Every valid profile: each level, with each set of extensions it allows.
allProfiles :: [Profile]
allProfiles =
    [ p
    | l <- levels
    , es <- subsequences [minBound .. maxBound]
    , Right p <- [mkProfile l es]
    ]

assertAll :: [Bool] -> Assertion
assertAll bs = assertBool (show (length (filter not bs)) <> " of " <> show (length bs) <> " fail") (and bs)

-- | The names, 'mkProfile', and the order and join laws, the last two over every profile.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Profile"
        [ testGroup
            "names"
            [ testProperty "parseLevel inverts levelName" $ \l ->
                parseLevel (levelName l) == Just l
            , testProperty "parseExtension inverts extensionName" $ \e ->
                parseExtension (extensionName e) == Just e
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
            , testProperty "accepts exactly the extensions its level allows" $ \l es ->
                case mkProfile l es of
                    Right p ->
                        profileLevel p == l
                            && profileExtensions p == Set.fromList es
                            && all ((<= l) . extensionRequires) es
                    Left (ExtensionNeedsLevel e need) ->
                        e `elem` es && need == extensionRequires e && need > l
            , testCase "reports the first refused extension" $
                mkProfile L0 [Symbolic, Propagate] @?= Left (ExtensionNeedsLevel Propagate L1)
            ]
        , testGroup
            "covers, over every profile"
            [ testCase "there are 67 profiles" $ length allProfiles @?= 67
            , testCase "is reflexive" $ assertAll [p `covers` p | p <- allProfiles]
            , testCase "is antisymmetric" $
                assertAll [p == q | p <- allProfiles, q <- allProfiles, p `covers` q, q `covers` p]
            , testCase "is transitive" $
                assertAll
                    [ p `covers` r
                    | p <- allProfiles
                    , q <- allProfiles
                    , p `covers` q
                    , r <- allProfiles
                    , q `covers` r
                    ]
            , testCase "levels are cumulative" $
                assertAll [level a `covers` level b == (b <= a) | a <- levels, b <- levels]
            ]
        , testGroup
            "the join, over every profile"
            [ testCase "covers both sides" $
                assertAll [(p <> q) `covers` p && (p <> q) `covers` q | p <- allProfiles, q <- allProfiles]
            , testCase "is the least such profile" $
                assertAll
                    [ r `covers` (p <> q)
                    | p <- allProfiles
                    , q <- allProfiles
                    , r <- allProfiles
                    , r `covers` p
                    , r `covers` q
                    ]
            , testCase "is associative" $
                assertAll
                    [ (p <> q) <> r == p <> (q <> r)
                    | p <- allProfiles
                    , q <- allProfiles
                    , r <- allProfiles
                    ]
            , testCase "is commutative" $
                assertAll [p <> q == q <> p | p <- allProfiles, q <- allProfiles]
            , testCase "has mempty as its identity" $ assertAll [p <> mempty == p | p <- allProfiles]
            ]
        ]
