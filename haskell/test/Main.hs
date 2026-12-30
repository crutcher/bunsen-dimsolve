-- | The unit and property tests, one group for each library module.
module Main (main) where

import Caliper.AlgebraSpec qualified
import Caliper.CompareSpec qualified
import Caliper.ConformanceSpec qualified
import Caliper.Corpus.IndexSpec qualified
import Caliper.Corpus.SelectSpec qualified
import Caliper.Corpus.SpliceSpec qualified
import Caliper.CorpusSpec qualified
import Caliper.DiagnosticSpec qualified
import Caliper.EvalSpec qualified
import Caliper.ExprSpec qualified
import Caliper.FactoredSpec qualified
import Caliper.InstantiateSpec qualified
import Caliper.MembershipSpec qualified
import Caliper.NumberSpec qualified
import Caliper.OperandSpec qualified
import Caliper.PathSpec qualified
import Caliper.PlanSpec qualified
import Caliper.ProfileSpec qualified
import Caliper.ResolveSpec qualified
import Caliper.ResultSpec qualified
import Caliper.RunSpec qualified
import Caliper.SemigroupSpec qualified
import Caliper.SignatureSpec qualified
import Caliper.StagesSpec qualified
import Caliper.StrategySpec qualified
import Caliper.SyntaxSpec qualified
import Caliper.SystemSpec qualified
import Caliper.TemplateSpec qualified
import Caliper.YamlSpec qualified
import Test.Tasty (defaultMain, testGroup)

-- | Runs every test group.
main :: IO ()
main =
    defaultMain $
        testGroup
            "caliper-contracts"
            [ Caliper.AlgebraSpec.tests
            , Caliper.CompareSpec.tests
            , Caliper.ConformanceSpec.tests
            , Caliper.Corpus.IndexSpec.tests
            , Caliper.Corpus.SelectSpec.tests
            , Caliper.Corpus.SpliceSpec.tests
            , Caliper.CorpusSpec.tests
            , Caliper.DiagnosticSpec.tests
            , Caliper.EvalSpec.tests
            , Caliper.ExprSpec.tests
            , Caliper.FactoredSpec.tests
            , Caliper.InstantiateSpec.tests
            , Caliper.MembershipSpec.tests
            , Caliper.NumberSpec.tests
            , Caliper.OperandSpec.tests
            , Caliper.PathSpec.tests
            , Caliper.PlanSpec.tests
            , Caliper.ProfileSpec.tests
            , Caliper.ResolveSpec.tests
            , Caliper.ResultSpec.tests
            , Caliper.RunSpec.tests
            , Caliper.SemigroupSpec.tests
            , Caliper.SignatureSpec.tests
            , Caliper.StagesSpec.tests
            , Caliper.StrategySpec.tests
            , Caliper.SyntaxSpec.tests
            , Caliper.SystemSpec.tests
            , Caliper.TemplateSpec.tests
            , Caliper.YamlSpec.tests
            ]
