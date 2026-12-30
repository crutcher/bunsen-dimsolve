-- | Tests of "DimSolve.Corpus.Select".
module DimSolve.Corpus.SelectSpec (tests) where

import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Corpus.Select
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    choose,
    elements,
    forAll,
    testProperty,
    vectorOf,
    (===),
 )

-- | A case's id: a topic and a name, of the characters ids have.
genId :: Gen Text
genId = do
    topic <- word
    name <- word
    pure (topic <> "/" <> name)
  where
    word = T.pack <$> (choose (1, 6) >>= (`vectorOf` elements "ab01_"))

glob :: Text -> Glob
glob = either (error . T.unpack) id . parseGlob

-- | An id, as a glob, matches itself, and only itself; and @*@ matches every id.
literal :: Property
literal = forAll genId $ \i -> forAll genId $ \j ->
    (matchGlob (glob i) i, matchGlob (glob i) j, matchGlob (glob "*") i) === (True, i == j, True)

-- | A glob made from an id by putting @?@ and @*@ for some of its characters matches it.
wildcards :: Property
wildcards = forAll genId $ \i -> forAll (traverse widen (T.unpack i)) $ \g ->
    matchGlob (glob (T.pack (concat g))) i === True
  where
    widen c = elements [[c], "?", "*", [c]]

-- | A selector, written, reads back the same.
roundTrip :: Property
roundTrip = forAll genId $ \i -> forAll (elements parts) $ \p ->
    fmap renderSelector (parseSelector (i <> p)) === Right (i <> p)
  where
    parts = ["", ":normalized", ":resolved", ":compiled", ":compiled/L2-latent", ":tests", ":tests/{a,b}*"]

-- | The tests of "DimSolve.Corpus.Select".
tests :: TestTree
tests =
    testGroup
        "DimSolve.Corpus.Select"
        [ testProperty "an id as a glob matches itself alone" literal
        , testProperty "? and * widen a glob" wildcards
        , testProperty "a selector reads back as written" roundTrip
        , testCase "alternatives, and nested ones" $
            map (matchGlob (glob "l{1,2{a,b}}/*")) ["l1/x", "l2a/x", "l2b/y", "l2/x", "l3/x"]
                @?= [True, True, True, False, False]
        , testCase "bad selectors" $ do
            either (const ()) (error . show) (parseSelector "l2/{a") @?= ()
            either (const ()) (error . show) (parseSelector "l2/a}") @?= ()
            either (const ()) (error . show) (parseSelector "l2/a:tests/") @?= ()
            either (const ()) (error . show) (parseSelector "l2/a:witness") @?= ()
        , testCase "scopes: the union of the selectors that match" $ do
            let sel = either (error . T.unpack) id . parseSelector
                s =
                    scopeOf
                        [sel "l2/*:compiled/L2", sel "l2/b*:compiled/L3", sel "*/bound:tests/big", sel "l3/*"]
                        "l2/bound"
            s @?= Scope False False (CompiledScope False ["L2", "L3"]) (TestsNamed [glob "big"])
            (testInScope s "big", testInScope s "node", compiledInScope s "L4") @?= (True, False, False)
            scopeOf [sel "l3/*"] "l2/bound" @?= noScope
            scopeOf [sel "l2/*", sel "l2/*:compiled/L2"] "l2/x"
                @?= fullScope{scopeCompiled = CompiledScope True ["L2"]}
            scopeOf [sel "l2/*:tests/a", sel "l2/*:tests"] "l2/x" @?= noScope{scopeTests = AllTests}
        ]
