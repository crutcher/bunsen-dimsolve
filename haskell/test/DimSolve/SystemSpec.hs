-- | Tests of "DimSolve.System".
module DimSolve.SystemSpec (tests) where

import Data.List (nub)
import Data.Text (Text)
import Data.Text.Encoding (encodeUtf8)
import DimSolve.Eval (EvalProblem (..), evalExpr, holds)
import DimSolve.Expr
import DimSolve.Operand (ratGt0, ratNe0)
import DimSolve.Path (DocPath, TermStep (..), docRoot, inTerm, (.!), (./))
import DimSolve.Resolve
import DimSolve.ResolveSpec (genResolvable)
import DimSolve.Signature (Time (..), bindingTime)
import DimSolve.Syntax (readCase)
import DimSolve.System
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    cover,
    elements,
    forAll,
    testProperty,
    vectorOf,
    (===),
 )

-- * Fixtures

name :: Text -> Name
name = either (error . show) id . mkName

resolved :: Text -> Resolved
resolved text = either (error . show) id (resolve =<< readCase (encodeUtf8 text))

-- | The system of a contract, written as YAML flow text.
systemOf :: Text -> System
systemOf c = purify (resolved ("contract: " <> c))

-- | Inputs that give every variable the same value, and nothing else.
everyVariable :: Rational -> Node -> Maybe Rational
everyVariable q = \case
    VarNode _ -> Just q
    _ -> Nothing

-- | Where the yielded dim @y[0]@ is written.
yPath :: DocPath
yPath = docRoot ./ "contract" ./ "yields" ./ "y" .! 0

-- * Generating inputs

-- | A resolved contract, from any case that resolves.
genResolved :: Gen Resolved
genResolved = either (error . show) id . resolve <$> genResolvable

-- | Values for the inputs: every parameter, variable and accepted dim.
genInputs :: Resolved -> Gen [(Node, Rational)]
genInputs r = do
    let nodes =
            map (ParamNode . fst) (resolvedParams r)
                <> map (VarNode . fst) (resolvedVariables r)
                <> [GivenDim n i | (n, es) <- resolvedAccepts r, i <- [0 .. length es - 1]]
    values <- vectorOf (length nodes) (elements [-2, -1, -1 / 2, 0, 1 / 3, 1, 2, 5])
    pure (zip nodes values)

-- * Laws

{- | Purification preserves meaning: every sym, dim and rule side has the
value that forward evaluation of its expression gives, with the same inputs.
-}
meaning :: Property
meaning = forAll genResolved $ \r -> forAll (genInputs r) $ \given ->
    let inputs = (`lookup` given)
        system = purify r
        value = evaluate system inputs
        env n = case kindOf r n of
            Just Parameter -> inputs (ParamNode n)
            Just Variable -> inputs (VarNode n)
            Just LetSym -> purified (value (SymNode n))
            Nothing -> Nothing
        forward = either (const Nothing) Just . evalExpr env
        purified :: Either e a -> Maybe a
        purified = either (const Nothing) Just
        get = \case
            Const q -> value' q
            Of n -> purified (value n)
        value' = Just
        rule n = lookup n (resolvedRules r)
        sides f n = case rule n of
            Just (Compare rel a b) -> f rel <$> forward a <*> forward b
            _ -> Nothing
        values =
            [(purified (value (SymNode n)), forward (symExpr s')) | (n, s') <- resolvedSyms r]
                <> [ (purified (value (YieldedDim n i)), forward e)
                   | (n, es) <- resolvedYields r
                   , (i, e) <- zip [0 ..] es
                   ]
                <> [ (get o, forward e)
                   | Equation (DimEquation n i) _ o _ <- systemEquations system
                   , Just es <- [lookup n (resolvedAccepts r)]
                   , e <- take 1 (drop i es)
                   ]
        truths =
            [ (holds rel <$> get a <*> get b, sides holds n)
            | RuleCheck n rel a b <- systemChecks system
            ]
                <> [ ((==) <$> get a <*> get b, sides (const (==)) n)
                   | Equation (RuleEquation n) a b _ <- systemEquations system
                   ]
     in cover 50 (not (null (resolvedYields r))) "yields"
            . cover 20 (not (null (resolvedSyms r))) "syms"
            $ (map fst values, map fst truths) === (map snd values, map snd truths)

-- | Every formula reads only inputs and nodes defined before it.
ordered :: Property
ordered = forAll genResolved $ \r ->
    let definitions = systemDefinitions (purify r)
        defined = map definedNode definitions
        isInput = \case
            ParamNode _ -> True
            VarNode _ -> True
            GivenDim _ _ -> True
            Quotient _ -> True
            Remainder _ -> True
            _ -> False
        readsOf = \case
            Applied _ os -> os
            Chosen _ a b t e -> [a, b, t, e]
            Same o -> [o]
            Opened _ os n -> Of n : os
        early (i, d) = and [isInput n || n `elem` take i defined | Of n <- readsOf (definedBy d)]
     in (all early (zip [0 ..] definitions), nub defined == defined) === (True, True)

-- | A node's binding time is the binding time of the expression it stands for.
times :: Property
times = forAll genResolved $ \r ->
    let system = purify r
        syms = [(nodeTime system (SymNode n), bindingTime r (symExpr s)) | (n, s) <- resolvedSyms r]
        yields =
            [ (nodeTime system (YieldedDim n i), bindingTime r e)
            | (n, es) <- resolvedYields r
            , (i, e) <- zip [0 ..] es
            ]
     in checkCoverage
            . cover 5 (any ((== CallTime) . snd) yields) "a call-time dim"
            $ map fst (syms <> yields) === map snd (syms <> yields)

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.System"
        [ testGroup
            "laws"
            [ testProperty "purification preserves meaning" meaning
            , testProperty "each formula reads only inputs and earlier nodes" ordered
            , testProperty "a node's time is its expression's binding time" times
            ]
        , testGroup
            "the running example"
            [ testCase "a direct read is an equation with a variable alone" $ do
                let system =
                        systemOf
                            "{params: {tile: {domain: int}},\
                            \ for_some: {b: {domain: int}, h: {domain: int}},\
                            \ accepts: {a: [b, [$add, [$mul, h, tile], 2]]}}\ninstances: {}"
                map equationRight (systemEquations system)
                    @?= [Of (VarNode (name "b")), Of (Term 1)]
                map equationLeft (systemEquations system)
                    @?= [Of (GivenDim (name "a") 0), Of (GivenDim (name "a") 1)]
                nodePath system (Term 0)
                    @?= inTerm (docRoot ./ "contract" ./ "accepts" ./ "a" .! 1) [TermStep "$add" 0]
                nodeTime system (Term 0) @?= CallTime
            , testCase "rules: an equality is an equation, a comparison a check" $ do
                let system =
                        systemOf
                            "{for_some: {w: {domain: int}, n: {domain: int}},\
                            \ rules: {wide: [$eq, w, [$mul, 2, n]], small: [$lt, w, 9], apart: [$ne, w, n]},\
                            \ accepts: {x: [n]}}"
                [o | Equation o _ _ _ <- systemEquations system]
                    @?= [DimEquation (name "x") 0, RuleEquation (name "wide")]
                [(n, rel) | RuleCheck n rel _ _ <- systemChecks system]
                    @?= [(name "small", Lt), (name "apart", Ne)]
            , testCase "checks: memberships in order, then comparison rules" $ do
                let system =
                        systemOf
                            "{for_some: {c: {domain: int}},\
                            \ let: {s: {be: [$mul, c, 2], domain: int}, t: c},\
                            \ accepts: {a: [c]}, yields: {y: [s]}}"
                [n | MemberCheck n _ _ <- systemChecks system]
                    @?= [ VarNode (name "c")
                        , SymNode (name "s")
                        , GivenDim (name "a") 0
                        , YieldedDim (name "y") 0
                        ]
            ]
        , testGroup
            "evaluation"
            [ testCase "an $if evaluates only the branch it picks" $ do
                let system =
                        systemOf
                            "{for_some: {c: {domain: int}},\
                            \ yields: {y: [[$if, [$lt, c, 0], [$ratio, 1, [$sub, c, c]], 7]]}}"
                    y = YieldedDim (name "y") 0
                evaluate system (everyVariable 2) y @?= Right 7
                evaluate system (everyVariable (-1)) y
                    @?= Left (Faulted (inTerm yPath [TermStep "$if" 1, TermStep "$ratio" 1]) (OperandOutside ratNe0 0))
            , testCase "a fault at the root is at its operand's path" $ do
                let system = systemOf "{for_some: {c: {domain: int}}, yields: {y: [[$div, c, [$sub, c, 4]]]}}"
                evaluate system (everyVariable 3) (YieldedDim (name "y") 0)
                    @?= Left (Faulted (inTerm yPath [TermStep "$div" 1]) (OperandOutside ratGt0 (-1)))
            , testCase "a declared requirement is a check, with its guards" $ do
                let system =
                        systemOf
                            "{for_some: {c: {domain: int}},\
                            \ requires: {q: {term: [$add, c, 1], domain: int, when: [[$gt, c, 0], [$lt, c, 9]]}},\
                            \ accepts: {a: [c]}}"
                [(n, [rel | (rel, _, _) <- gs]) | RequiredCheck n _ _ gs <- systemChecks system]
                    @?= [(name "q", [Gt, Lt])]
            , testCase "an input with no value" $ do
                let system = systemOf "{for_some: {c: {domain: int}}, yields: {y: [[$add, c, 1]]}}"
                evaluate system (const Nothing) (YieldedDim (name "y") 0)
                    @?= Left (NotGiven (VarNode (name "c")))
            , testCase "a sym is evaluated from its definition" $ do
                let system =
                        systemOf
                            "{for_some: {c: {domain: int}}, let: {s: [$mul, c, 3]}, yields: {y: [s]}}"
                evaluate system (everyVariable 2) (YieldedDim (name "y") 0) @?= Right 6
                evaluate system (everyVariable 2) (SymNode (name "s")) @?= Right 6
            ]
        ]
