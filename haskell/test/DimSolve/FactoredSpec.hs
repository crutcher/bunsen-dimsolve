-- | Tests of "DimSolve.Factored": blocks factored at instantiate, and solved at a call.
module DimSolve.FactoredSpec (
    tests,
    WithBlocks (..),
    genBlocked,
) where

import Data.ByteString qualified as B
import Data.List.NonEmpty (NonEmpty (..))
import Data.Map.Strict qualified as Map
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Diagnostic (renderDiagnostic)
import DimSolve.Eval (evalExpr)
import DimSolve.Expr
import DimSolve.Factored
import DimSolve.Instantiate
import DimSolve.Membership (Written (..))
import DimSolve.Number (maxMagnitude)
import DimSolve.Plan
import DimSolve.Resolve
import DimSolve.Signature (Time (..))
import DimSolve.Syntax
import DimSolve.System
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    chooseInt,
    conjoin,
    counterexample,
    cover,
    elements,
    forAll,
    frequency,
    testProperty,
    vectorOf,
    (===),
 )

-- * Generated contracts

{- | A contract whose dims hold blocks of affine equations, an instance's
parameter values, and a call's given shapes.
-}
data WithBlocks = WithBlocks Case (Map.Map Name Rational) (Named [Rational])
    deriving stock (Show)

name :: Text -> Name
name = either (error . show) id . mkName

{- | A contract of affine dims over a parameter @p@, a variable @b@ read by the
first dim, and up to three variables @v0@, @v1@, @v2@, in as many dims or one
more after it. Each variable's coefficient in a dim is nothing, a constant,
@p@, @p + 1@, a division by @p@ or by 2, the variable twice, or @b@, which is
known only at the call; each dim's rest is a constant, @b@, or @p · b@. Its
instance and its call come from a witness, with the call's dims sometimes
changed: one to another small value, @b@'s to a value outside the dims'
membership, or one to the edge of the bound. Sometimes the second dim is
the first with @p@'s value written for @p@, so that the instance makes a
block singular.
-}
genBlocked :: Gen WithBlocks
genBlocked = do
    nVars <- elements [1, 2, 2, 3]
    nDims <- elements [nVars, nVars, nVars + 1]
    integral <- elements [False, True]
    let p = name "p"
        b = name "b"
        vs = [name ("v" <> T.pack (show i)) | i <- [0 .. nVars - 1]]
        domain d = Written d Nothing Nothing Nothing Nothing Nothing Nothing Nothing Nothing
    pValue <- elements [-1, 0, 1 / 2, 1 / 2, 1, 2, 2, 3]
    bValue <- elements [1, 2, 3]
    vValues <-
        vectorOf
            nVars
            (frequency [(6, elements [1, 2, 3, 4]), (1, elements ([0, -1] <> [1 / 2 | not integral]))])
    drawn <- vectorOf nDims $ do
        terms <- concat <$> traverse (term p b) vs
        rest <-
            frequency
                [ (2, Number <$> elements [0, 1, 2, 5])
                , (2, pure (Ref b))
                , (1, pure (Apply Mul [Ref p, Ref b]))
                ]
        pure (if null terms then rest else Apply Add (terms <> [rest]))
    -- Sometimes the second dim is the first with p's value, when not 0, for p: singular at the instance.
    mirrored <- frequency [(5, pure False), (1, pure True)]
    let dims = case drawn of
            d0 : _ : more | mirrored, pValue /= 0 -> d0 : withValue p pValue d0 : more
            _ -> drawn
        values = Map.fromList ((p, pValue) : (b, bValue) : zip vs vValues)
        forward e = either (const 1) id (evalExpr (`Map.lookup` values) e)
        x = name "x"
        written = Ref b : dims
        contract =
            Contract
                Nothing
                Nothing
                Nothing
                (Just [(p, domain "rat")])
                ((b, domain "int") : [(v, domain (if integral then "int" else "rat")) | v <- vs])
                []
                []
                []
                [(x, written)]
                []
    given <- changed (map forward written)
    pure
        ( WithBlocks
            (Case contract (Just [(name "i0", GivenValues [(p, pValue)])]) [])
            (Map.fromList [(p, pValue)])
            [(x, given)]
        )
  where
    term p b v =
        frequency
            [ (2, pure [])
            , (4, (\c -> [Apply Mul [Number c, Ref v]]) <$> elements [1, 2, 3, 1, -1])
            , (1, pure [Ref v, Ref v])
            , (3, pure [Apply Mul [Ref p, Ref v]])
            , (1, pure [Apply Mul [Apply Add [Ref p, Number 1], Ref v]])
            , (1, pure [Apply Quot [Ref v, Ref p]])
            , (2, pure [Apply Quot [Ref v, Number 2]])
            , (1, pure [Apply Mul [Ref b, Ref v]])
            ]
    changed dims =
        frequency
            [ (6, pure dims)
            , (2, (\i v -> set i v dims) <$> chooseInt (1, length dims - 1) <*> elements [0, -1, 1 / 2, 1, 2, 5])
            , (1, (\v -> set 0 v dims) <$> elements [0, 1 / 2])
            ,
                ( 3
                , (\i v -> set i v dims)
                    <$> chooseInt (1, length dims - 1)
                    <*> elements [fromInteger maxMagnitude, fromInteger maxMagnitude - 1, 2 ^ (52 :: Int)]
                )
            ]
    set i v xs = [if j == i then v else x | (j, x) <- zip [0 :: Int ..] xs]
    withValue p v = \case
        Ref n | n == p -> Number v
        Apply op es -> Apply op (map (withValue p v) es)
        e -> e

resolved :: Case -> Resolved
resolved = either (error . show . map renderDiagnostic) id . resolve

-- * Laws

{- | Wherever a block is factored at instantiate, solving it by substitution
gives what exact elimination gives, whatever the values it reads at the call:
the solution, the values past the bound, or a value with none.
-}
solvesAsElimination :: Property
solvesAsElimination = forAll genBlocked $ \(WithBlocks c params _) ->
    let r = resolved c
        s0 = purify r
        factored = case determine SolveL2 s0 of
            Solvable cases -> case instantiate r cases params of
                Right concrete ->
                    [ (s, b, f)
                    | k <- foldr (:) [] concrete
                    , let s = concreteSystem k
                    , b <- concreteBlocks k
                    , Just f <- [factor s (known s) b]
                    ]
                Left _ -> []
            _ -> []
        known s n =
            either (const Nothing) Just (evaluate s (\case ParamNode q -> Map.lookup q params; _ -> Nothing) n)
     in checkCoverage
            . cover 20 (not (null factored)) "a block factored"
            $ forAll (vectorOf 6 genRead)
            $ \drawn ->
                conjoin
                    [ counterexample (show (b, drawn)) (solveFactored s b f value === solveBlock s value b)
                    | (s, b, f) <- factored
                    , let callTime = [n | Of n <- blockReads s b, nodeTime s n == CallTime]
                          given = Map.fromList (zip callTime drawn)
                          value = \case
                            Const q -> Just q
                            Of n
                                | nodeTime s n <= ParameterTime -> known s n
                                | otherwise -> Map.findWithDefault Nothing n given
                    ]
  where
    genRead =
        frequency
            [ (8, Just <$> elements [-2, -1, 0, 1 / 3, 1, 2, 7])
            ,
                ( 2
                , Just <$> elements [fromInteger maxMagnitude, negate (fromInteger maxMagnitude), 2 ^ (52 :: Int)]
                )
            , (1, pure Nothing)
            ]

-- * Fixed examples

-- | A case, from its lines.
caseOf :: [Text] -> Resolved
caseOf ls = case resolve =<< readCase (B.concat [encode l <> "\n" | l <- ls]) of
    Left ds -> error (show (map renderDiagnostic ds))
    Right r -> r
  where
    encode = B.pack . map (fromIntegral . fromEnum) . T.unpack

-- | The only block of a contract at L2, and its system.
onlyBlock :: Resolved -> (System, Block)
onlyBlock r = case determine SolveL2 s of
    Solvable (SolveCase{caseSchedule = g} :| []) | [b] <- scheduleBlocks g -> (s, b)
    d -> error (show d)
  where
    s = purify r

-- | The values of a contract's parameter-time nodes, given its parameters'.
knownFrom :: System -> [(Text, Rational)] -> Node -> Maybe Rational
knownFrom s ps n =
    either
        (const Nothing)
        Just
        (evaluate s (\case ParamNode q -> lookup q [(name k, v) | (k, v) <- ps]; _ -> Nothing) n)

-- | The given dims of a contract's one shape, as an operand's value.
givenDims :: System -> [(Text, Rational)] -> [Maybe Rational] -> Operand -> Maybe Rational
givenDims s ps xs = \case
    Const q -> Just q
    Of (GivenDim _ i) -> case drop i xs of
        x : _ -> x
        [] -> Nothing
    Of n -> knownFrom s ps n

factoredBlock :: Assertion
factoredBlock = do
    let r =
            caseOf
                [ "contract:"
                , "  params: {k: {domain: int}}"
                , "  for_some: {h: {domain: int}, w: {domain: int}}"
                , "  accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w]]}"
                , "instances: {}"
                ]
        (s, b) = onlyBlock r
    factorable s b @?= True
    case factor s (knownFrom s [("k", 2)]) b of
        Nothing -> assertFailure "not factored"
        Just f -> do
            let value = givenDims s [("k", 2)] [Just 7, Just 1]
            solveFactored s b f value
                @?= BlockSolved (Map.fromList [(VarNode (name "h"), 3), (VarNode (name "w"), 2)]) []
            solveFactored s b f value @?= solveBlock s value b

callTimeCoefficients :: Assertion
callTimeCoefficients = do
    let r =
            caseOf
                [ "contract:"
                , "  for_some: {b: {domain: int}, h: {domain: int}, w: {domain: int}}"
                , "  accepts: {a: [b, [$add, h, [$mul, b, w]], [$sub, h, w]]}"
                ]
        (s, b) = onlyBlock r
    factorable s b @?= False
    fmap factoredInverse (factor s (const Nothing) b) @?= Nothing

singularAtInstantiate :: Assertion
singularAtInstantiate = do
    let r =
            caseOf
                [ "contract:"
                , "  params: {k: {domain: int}}"
                , "  for_some: {h: {domain: int}, w: {domain: int}}"
                , "  accepts: {a: [[$add, h, [$mul, k, w]], [$add, h, w]]}"
                , "instances: {}"
                ]
        (s, b) = onlyBlock r
    fmap factoredInverse (factor s (knownFrom s [("k", 1)]) b) @?= Nothing
    fmap factoredInverse (factor s (knownFrom s [("k", 2)]) b) @?= Just [[1, -2], [-1, 1]]

blockedRest :: Assertion
blockedRest = do
    let r =
            caseOf
                [ "contract:"
                , "  for_some: {h: {domain: int}, w: {domain: int}}"
                , "  accepts: {a: [[$add, h, w], [$sub, h, w]]}"
                ]
        (s, b) = onlyBlock r
    case factor s (const Nothing) b of
        Nothing -> assertFailure "not factored"
        Just f -> do
            let value = givenDims s [] [Just 6, Nothing]
            solveFactored s b f value @?= BlockBlocked
            solveBlock s value b @?= BlockBlocked

pastTheBound :: Assertion
pastTheBound = do
    let r =
            caseOf
                [ "contract:"
                , "  for_some: {h: {domain: int}, w: {domain: int}}"
                , "  accepts: {a: [[$add, h, [$mul, 2, w]], [$sub, w, h]]}"
                ]
        (s, b) = onlyBlock r
        m = fromInteger maxMagnitude
    case factor s (const Nothing) b of
        Nothing -> assertFailure "not factored"
        Just f -> do
            let value = givenDims s [] [Just m, Just m]
            solveFactored s b f value
                @?= BlockSolved (Map.fromList [(VarNode (name "h"), -m / 3)]) [VarNode (name "w")]
            solveFactored s b f value @?= solveBlock s value b

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Factored"
        [ testGroup
            "laws"
            [testProperty "a factored block solves as elimination does" solvesAsElimination]
        , testGroup
            "examples"
            [ testCase "a block over a parameter is factored, and solved by substitution" factoredBlock
            , testCase "a block whose coefficients read a call-time value is not factored" callTimeCoefficients
            , testCase "a block singular at the instance's values is not factored" singularAtInstantiate
            , testCase "a value the block reads that has none blocks it, as it blocks elimination" blockedRest
            , testCase "a value past the bound has none, as elimination gives it" pastTheBound
            ]
        ]
