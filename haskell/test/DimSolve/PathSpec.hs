-- | Tests of "DimSolve.Path".
module DimSolve.PathSpec (tests, genPath) where

import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Expr (operatorWord, relationWord)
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

{- | Any identifier, as names and the format's keys are: none holds @$@, as
every step's operator does, and an operator's word without its @$@ is one.
-}
genName :: Gen Text
genName =
    oneof
        [ do
            c <- elements ('_' : ['a' .. 'z'])
            cs <- listOf (elements ('_' : ['a' .. 'z'] <> ['0' .. '9']))
            pure (T.pack (c : take 8 cs))
        , elements
            (map (T.drop 1 . operatorWord) [minBound ..] <> map (T.drop 1 . relationWord) [minBound ..])
        ]

-- | A step into a list: an operator's or a relation's.
genStep :: Gen TermStep
genStep =
    TermStep
        <$> elements (map operatorWord [minBound ..] <> map relationWord [minBound ..])
        <*> chooseInt (0, 5)

-- | Any path whose keys are identifiers.
genPath :: Gen Path
genPath =
    oneof
        [ inValues <$> genName
        , inAccept <$> genName <*> chooseInt (0, 20)
        , do
            ss <- listOf (oneof [Key <$> genName, Index <$> chooseInt (0, 20)])
            term <- listOf genStep
            pure (inTerm (doc ss) term)
        ]

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Path"
        [ testCase "the spec's examples" $ do
            renderPath (inDocument (docRoot ./ "contract" ./ "accepts" ./ "a" .! 1))
                @?= "accepts.a[1]"
            renderPath (inDocument (docRoot ./ "contract" ./ "for_some" ./ "h_win"))
                @?= "for_some.h_win"
            renderPath
                (inTerm (docRoot ./ "contract" ./ "accepts" ./ "a" .! 1) [TermStep "$add" 0, TermStep "$mul" 1])
                @?= "accepts.a[1].$add[0].$mul[1]"
            renderPath
                (inTerm (docRoot ./ "contract" ./ "yields" ./ "y" .! 0) [TermStep "$if" 1, TermStep "$div" 1])
                @?= "yields.y[0].$if[1].$div[1]"
            renderPath (inValues "tile") @?= "$values.tile"
            renderPath (inAccept "x" 0) @?= "$accept.x[0]"
            renderPath (inDocument (docRoot ./ "contract" ./ "accepts")) @?= "accepts"
            renderPath (inDocument (docRoot ./ "invocations" ./ "lost" ./ "instance"))
                @?= "$case.invocations.lost.instance"
            renderPath (inDocument (docRoot ./ "contract")) @?= "$case.contract"
            renderPath (inDocument docRoot) @?= "$case"
        , testCase "a list at the root" $
            renderPath (inDocument (docRoot .! 2 ./ "a")) @?= "$case[2].a"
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
