-- | The unit and property tests, one group for each library module.
module Main (main) where

import DimSolve.AlgebraSpec qualified
import DimSolve.CompareSpec qualified
import DimSolve.ConformanceSpec qualified
import DimSolve.Corpus.IndexSpec qualified
import DimSolve.Corpus.SelectSpec qualified
import DimSolve.Corpus.SpliceSpec qualified
import DimSolve.CorpusSpec qualified
import DimSolve.DiagnosticSpec qualified
import DimSolve.EvalSpec qualified
import DimSolve.ExprSpec qualified
import DimSolve.FactoredSpec qualified
import DimSolve.InstantiateSpec qualified
import DimSolve.MembershipSpec qualified
import DimSolve.NumberSpec qualified
import DimSolve.OperandSpec qualified
import DimSolve.PathSpec qualified
import DimSolve.PlanSpec qualified
import DimSolve.ProfileSpec qualified
import DimSolve.ResolveSpec qualified
import DimSolve.ResultSpec qualified
import DimSolve.RunSpec qualified
import DimSolve.SemigroupSpec qualified
import DimSolve.SignatureSpec qualified
import DimSolve.StagesSpec qualified
import DimSolve.StrategySpec qualified
import DimSolve.SyntaxSpec qualified
import DimSolve.SystemSpec qualified
import DimSolve.TemplateSpec qualified
import DimSolve.YamlSpec qualified
import Test.Tasty (defaultMain, testGroup)

-- | Runs every test group.
main :: IO ()
main =
    defaultMain $
        testGroup
            "dimsolve"
            [ DimSolve.AlgebraSpec.tests
            , DimSolve.CompareSpec.tests
            , DimSolve.ConformanceSpec.tests
            , DimSolve.Corpus.IndexSpec.tests
            , DimSolve.Corpus.SelectSpec.tests
            , DimSolve.Corpus.SpliceSpec.tests
            , DimSolve.CorpusSpec.tests
            , DimSolve.DiagnosticSpec.tests
            , DimSolve.EvalSpec.tests
            , DimSolve.ExprSpec.tests
            , DimSolve.FactoredSpec.tests
            , DimSolve.InstantiateSpec.tests
            , DimSolve.MembershipSpec.tests
            , DimSolve.NumberSpec.tests
            , DimSolve.OperandSpec.tests
            , DimSolve.PathSpec.tests
            , DimSolve.PlanSpec.tests
            , DimSolve.ProfileSpec.tests
            , DimSolve.ResolveSpec.tests
            , DimSolve.ResultSpec.tests
            , DimSolve.RunSpec.tests
            , DimSolve.SemigroupSpec.tests
            , DimSolve.SignatureSpec.tests
            , DimSolve.StagesSpec.tests
            , DimSolve.StrategySpec.tests
            , DimSolve.SyntaxSpec.tests
            , DimSolve.SystemSpec.tests
            , DimSolve.TemplateSpec.tests
            , DimSolve.YamlSpec.tests
            ]
