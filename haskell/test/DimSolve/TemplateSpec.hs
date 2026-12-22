-- | Tests of "DimSolve.Template".
module DimSolve.TemplateSpec (tests) where

import Data.ByteString qualified as B
import Data.Text (Text)
import DimSolve.Diagnostic (renderDiagnostic)
import DimSolve.Path (renderPath)
import DimSolve.Plan (Determination (..), SolverLevel (..), determine, publishedAt)
import DimSolve.Resolve (Resolved, resolve)
import DimSolve.Signature (ImpliedRule (..))
import DimSolve.Syntax (readCase)
import DimSolve.System (purify)
import DimSolve.Template
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))

-- | A contract, from its fields as YAML flow text, resolved, with no instances.
contractOf :: [B.ByteString] -> Resolved
contractOf fields =
    either (error . show . map renderDiagnostic) id (resolve =<< readCase text)
  where
    text =
        "contract: {"
            <> B.intercalate ", " fields
            <> "}"
            <> if any ("params" `B.isPrefixOf`) fields then "\ninstances: {}" else ""

-- | A contract's complete template, at a level.
templateAt :: SolverLevel -> [B.ByteString] -> Template
templateAt l fields = let r = contractOf fields in completeTemplate r (determine l (purify r))

-- | Each item's path, with whether pruning marks it.
marks :: (a -> Text) -> [Marked a] -> [(Text, Bool)]
marks at = map (\(Marked x pruned) -> (at x, pruned))

impliedMarks :: [Marked ImpliedRule] -> [(Text, Bool)]
impliedMarks = marks (renderPath . impliedAt)

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Template"
        [ testCase "a variable's membership covers a call requirement on its name, not one on an expression" $
            impliedMarks
                ( templateCall
                    ( templateAt
                        SolveL0
                        [ "for_some: {h: {domain: int, ge: 1}, w: {domain: int}}"
                        , "accepts: {a: [h, w]}"
                        , "yields: {y: [h, w, (+ h 1)]}"
                        ]
                    )
                )
                @?= [("contract.yields.y[0]", True), ("contract.yields.y[1]", False), ("contract.yields.y[2]", False)]
        , testCase "a call requirement covers a later one with the same operand" $
            impliedMarks
                ( templateCall
                    ( templateAt
                        SolveL0
                        ["for_some: {h: {domain: int}}", "accepts: {a: [h]}", "yields: {y: [(* h 2), (* h 2)]}"]
                    )
                )
                @?= [("contract.yields.y[0]", False), ("contract.yields.y[1]", True)]
        , testCase "every determinacy condition is listed; a block is never marked" $ do
            let t =
                    templateAt
                        SolveL2
                        [ "params: {k: {domain: int}, tile: {domain: int, ge: 1}}"
                        , "for_some: {h: {domain: rat}, w: {domain: rat}, v: {domain: rat}}"
                        , "accepts: {a: [(+ h (* k w)), (- h w), (* v tile)]}"
                        ]
            fmap (marks (renderPath . publishedAt)) (templateDeterminacy t)
                @?= Just [("contract.accepts.a[0]", False), ("contract.accepts.a[2]/1", True)]
        , testCase "there are no determinacy conditions unless the determination is solvable" $ do
            let r = contractOf ["for_some: {h: {domain: int}, w: {domain: int}}", "accepts: {a: [(+ h w)]}"]
                d = determine SolveL1 (purify r)
            (isSolvable d, templateDeterminacy (completeTemplate r d)) @?= (False, Nothing)
        ]
  where
    isSolvable = \case
        Solvable _ -> True
        _ -> False
