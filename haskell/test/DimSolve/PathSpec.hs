-- | Tests of "DimSolve.Path".
module DimSolve.PathSpec (tests, genPath) where

import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Path
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    chooseInt,
    elements,
    forAll,
    listOf,
    oneof,
    testProperty,
    (===),
    (==>),
 )

-- | Any identifier, as names and the format's keys are.
genName :: Gen Text
genName = do
    c <- elements ('_' : ['a' .. 'z'])
    cs <- listOf (elements ('_' : ['a' .. 'z'] <> ['0' .. '9']))
    pure (T.pack (c : take 8 cs))

-- | Any path whose keys are identifiers.
genPath :: Gen Path
genPath =
    oneof
        [ inValues <$> genName
        , do
            ss <- listOf (oneof [Key <$> genName, Index <$> chooseInt (0, 20)])
            term <- listOf (chooseInt (0, 5))
            pure (inTerm (doc ss) term)
        ]

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Path"
        [ testCase "the spec's examples" $ do
            renderPath (inDocument (docRoot ./ "contract" ./ "accepts" ./ "a" .! 1))
                @?= "contract.accepts.a[1]"
            renderPath (inDocument (docRoot ./ "contract" ./ "for_some" ./ "h_win"))
                @?= "contract.for_some.h_win"
            renderPath (inTerm (docRoot ./ "contract" ./ "accepts" ./ "a" .! 1) [0, 1])
                @?= "contract.accepts.a[1]/0/1"
            renderPath (inValues "tile") @?= "$values.tile"
            renderPath (inDocument docRoot) @?= "(root)"
        , testCase "a list at the root" $
            renderPath (inDocument (docRoot .! 2 ./ "a")) @?= "[2].a"
        , testProperty "./ and .! build the path doc gives" $
            forAll (listOf (oneof [Key <$> genName, Index <$> chooseInt (0, 9)])) $ \ss ->
                foldl step docRoot ss === doc ss
        , testProperty "segments gives back the steps" $
            forAll (listOf (oneof [Key <$> genName, Index <$> chooseInt (0, 9)])) $ \ss ->
                segments (doc ss) === ss
        , testProperty "distinct paths render distinctly" $
            forAll genPath $ \p -> forAll genPath $ \q ->
                p /= q ==> renderPath p /= renderPath q
        ]
  where
    step d = \case
        Key k -> d ./ k
        Index i -> d .! i
