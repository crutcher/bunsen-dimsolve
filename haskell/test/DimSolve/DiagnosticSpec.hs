-- | Tests of "DimSolve.Diagnostic".
module DimSolve.DiagnosticSpec (tests) where

import Data.Char (isAsciiLower)
import Data.List (nub, sort)
import Data.Text qualified as T
import DimSolve.Diagnostic
import DimSolve.Path (renderPath)
import DimSolve.PathSpec (genPath)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    elements,
    forAll,
    listOf,
    resize,
    shuffle,
    testProperty,
    (===),
 )

-- | Any problem.
genDiagnostic :: Gen Diagnostic
genDiagnostic = Diagnostic <$> genPath <*> elements [minBound ..]

-- | A problem's sort key, as the spec gives it.
key :: Diagnostic -> (T.Text, T.Text)
key (Diagnostic at code) = (renderPath at, codeName code)

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Diagnostic"
        [ testCase "codes are named in snake_case, each differently" $ do
            let names = map codeName [minBound ..]
            nub names @?= names
            filter (T.any (\c -> not (isAsciiLower c || c == '_'))) names @?= []
        , testCase "read reports the spec's read codes" $
            [codeName c | c <- [minBound ..], Read `elem` codeStages c]
                @?= [ "yaml"
                    , "wrong_kind"
                    , "unknown_key"
                    , "missing_key"
                    , "syntax"
                    , "not_a_number"
                    , "reserved_name"
                    , "text_form"
                    , "arity"
                    , "bound"
                    ]
        , testCase "resolve reports the other codes, and bound" $
            [codeName c | c <- [minBound ..], Resolve `elem` codeStages c]
                @?= [ "unknown_name"
                    , "duplicate_name"
                    , "relation_position"
                    , "let_order"
                    , "membership_form"
                    , "given_mismatch"
                    , "operand_domain"
                    , "never_holds"
                    , "bound"
                    ]
        , testProperty "sorted problems are in key order, each once" $
            forAll (resize 30 (listOf genDiagnostic)) $ \ds ->
                map key (sortDiagnostics ds) === nub (sort (map key ds))
        , testProperty "the order doesn't depend on the order found" $
            forAll (resize 30 (listOf genDiagnostic)) $ \ds -> forAll (shuffle ds) $ \ds' ->
                map key (sortDiagnostics ds') === map key (sortDiagnostics ds)
        , testProperty "sorting is idempotent" $
            forAll (resize 30 (listOf genDiagnostic)) $ \ds ->
                sortDiagnostics (sortDiagnostics ds) === sortDiagnostics ds
        ]
