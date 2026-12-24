-- | Tests of "DimSolve.Expr".
module DimSolve.ExprSpec (tests, genExpr, genName, tagged) where

import Data.Either (isRight)
import Data.Ratio ((%))
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Diagnostic (Code (..))
import DimSolve.Expr
import DimSolve.Path (TermStep (..))
import DimSolve.Profile (Level (..))
import DimSolve.SExpr
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    arbitrary,
    checkCoverage,
    chooseInt,
    chooseInteger,
    cover,
    elements,
    forAll,
    frequency,
    listOf,
    oneof,
    sized,
    suchThat,
    testProperty,
    vectorOf,
    (.&&.),
    (===),
 )

-- | Any name, an operator's word without its @$@ among them.
genName :: Gen Name
genName =
    frequency
        [ (3, elements [n | Right n <- map mkName ["a", "b", "h_win", "tile", "max", "div", "y", "n"]])
        , (1, genFresh)
        ]
  where
    genFresh = do
        c <- elements ('_' : ['a' .. 'z'] <> ['A' .. 'Z'])
        cs <- take 6 <$> listOf (elements ('_' : ['a' .. 'z'] <> ['0' .. '9']))
        either (const genFresh) pure (mkName (T.pack (c : cs)))

-- | Any expression, every operator with an arity it takes.
genExpr :: Gen Expr
genExpr = sized go
  where
    go n
        | n <= 1 = leaf
        | otherwise = frequency [(1, leaf), (3, node n)]
    leaf =
        oneof
            [ Number <$> ((%) <$> chooseInteger (-50, 50) <*> chooseInteger (1, 4))
            , Number . fromInteger <$> arbitrary
            , Ref <$> genName
            ]
    node n =
        oneof
            [ do
                op <- elements [minBound ..]
                k <- case operatorArity op of
                    Exactly k -> pure k
                    AtLeast k -> chooseInt (k, k + 2)
                    Between lo hi -> chooseInt (lo, hi)
                Apply op <$> vectorOf k (go (n `div` (k + 1)))
            , Compare <$> elements [minBound ..] <*> go (n `div` 3) <*> go (n `div` 3)
            ]

-- | Any expression with at least one operator or relation in it.
genApplied :: Gen Expr
genApplied = genExpr `suchThat` (not . null . listPaths . exprSExpr)

-- | The term path of every sub-term, the whole included.
termPaths :: SExpr -> [[Int]]
termPaths = \case
    Atom _ -> [[]]
    List [] -> [[]]
    List (_ : args) -> [] : [i : p | (i, a) <- zip [0 ..] args, p <- termPaths a]

-- | The paths of the atoms that are arguments: every leaf but the operators.
leafPaths :: SExpr -> [[Int]]
leafPaths e = [p | p <- termPaths e, Just (Atom _) <- [subTerm p e]]

-- | The paths of the lists.
listPaths :: SExpr -> [[Int]]
listPaths e = [p | p <- termPaths e, Just (List _) <- [subTerm p e]]

{- | The term path that argument indices give into an S-expression, each step
named by its list's first token.
-}
tagged :: SExpr -> [Int] -> [TermStep]
tagged e = \case
    [] -> []
    i : is -> case e of
        List (Atom w : args) | (a : _) <- drop i args -> TermStep w i : tagged a is
        _ -> error "tagged: no term at these indices"

-- | Changes the sub-term at a term path.
modifyAt :: [Int] -> (SExpr -> SExpr) -> SExpr -> SExpr
modifyAt [] f e = f e
modifyAt (i : is) f e = case e of
    List (h : args) -> List (h : zipWith at [0 ..] args)
      where
        at j a = if j == i then modifyAt is f a else a
    _ -> e

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.Expr"
        [ testGroup
            "names"
            [ testCase "the name grammar is lowercase snake_case" $ do
                map (fmap nameText . mkName) ["h_win", "x1", "a_1_b", "n"]
                    @?= map Right ["h_win", "x1", "a_1_b", "n"]
                map mkName ["_", "_p", "c_", "a__b", "H", "hWin", "Off", "2x", "a-b", "", "$1", "λ"]
                    @?= replicate 12 (Left NotAName)
            , testCase "the reserved words: Python's keywords, YAML's words" $ do
                filter isReserved ["true", "false", "null", "yes", "no", "on", "off"]
                    @?= ["true", "false", "null", "yes", "no", "on", "off"]
                filter isReserved ["neg", "div", "mod", "floor", "ceil", "min", "max", "abs", "if"]
                    @?= ["if"]
                filter isReserved ["class", "lambda", "yield", "async", "match", "case", "type"]
                    @?= ["class", "lambda", "yield", "async", "match", "case", "type"]
                filter isReserved ["y", "n", "print", "len", "int", "self"] @?= []
                map mkName ["off", "class", "type", "if"] @?= replicate 4 (Left ReservedWord)
            , testCase "an operator's word is a name, and the operator is not" $ do
                map (fmap nameText . mkName) ["max", "div", "neg", "ratio", "add"]
                    @?= map Right ["max", "div", "neg", "ratio", "add"]
                map mkName ["$max", "$div", "$add", "$x", "$"] @?= replicate 5 (Left NotAName)
            , testProperty "a name's text is a name" $
                forAll genName $
                    \n -> mkName (nameText n) === Right n
            ]
        , testGroup
            "operators"
            [ testCase "the spec's table: spelling, arity and level" $
                [(operatorWord o, operatorArity o, operatorLevel o) | o <- [minBound ..]]
                    @?= [ ("$add", AtLeast 2, L0)
                        , ("$mul", AtLeast 2, L0)
                        , ("$sub", Exactly 2, L0)
                        , ("$neg", Exactly 1, L0)
                        , ("$ratio", Exactly 2, L0)
                        , ("$div", Exactly 2, L3)
                        , ("$mod", Exactly 2, L3)
                        , ("$floor", Exactly 1, L3)
                        , ("$ceil", Exactly 1, L3)
                        , ("$min", AtLeast 2, L4)
                        , ("$max", AtLeast 2, L4)
                        , ("$abs", Exactly 1, L4)
                        , ("$if", Between 1 3, L4)
                        , ("$pow", Exactly 2, L5)
                        ]
            , testCase "the relations" $
                [(relationWord r, relationLevel r) | r <- [minBound ..]]
                    @?= [("$eq", L0), ("$lt", L4), ("$le", L4), ("$gt", L4), ("$ge", L4), ("$ne", L4)]
            ]
        , testGroup
            "reading"
            [ testProperty "readExpr reads what exprSExpr writes" roundTrip
            , testProperty "and so does the text" $
                forAll genExpr $ \e ->
                    let text = renderSExpr (exprSExpr e)
                     in (readExpr =<< either (const (Left [])) Right (readSExpr text)) === Right e
            , testProperty "a reserved word as an argument is reserved_name, at its path" $
                replaced (elements ["if", "true", "off", "class", "type"]) ReservedName
            , testProperty "a token that is no atom is syntax, at its path" $
                replaced
                    ( elements
                        [ "1.5"
                        , "007"
                        , "a-b"
                        , "+"
                        , "3/0"
                        , "λ"
                        , "Off"
                        , "NULL"
                        , "_p"
                        , "a__b"
                        , "$x"
                        , "$foo"
                        , "$add"
                        , "$neg"
                        , "$lt"
                        ]
                    )
                    Syntax
            , testProperty "a wrong number of arguments is arity, at the list's path" wrongArity
            , testProperty "a list headed by no operator is syntax, at its path" $
                forAll genApplied $ \e ->
                    let s = exprSExpr e
                     in forAll (elements (listPaths s)) $ \p ->
                            forAll (elements ["f", "add", "max", "if", "1", "$foo", "$x", "+"]) $ \h ->
                                readExpr (modifyAt p (unhead h) s) === Left [(tagged s p, Syntax)]
            , testCase "the spec's examples" $ do
                let read' t = either (const (Left [])) readExpr (readSExpr t)
                read' "($le ($mul area c) 1048576)"
                    @?= Right (Compare Le (Apply Mul [ref "area", ref "c"]) (Number 1048576))
                read' "($if ($lt offset 0) ($add pad ($neg offset)) pad)"
                    @?= Right
                        ( Apply
                            If
                            [ Compare Lt (ref "offset") (Number 0)
                            , Apply Add [ref "pad", Apply Neg [ref "offset"]]
                            , ref "pad"
                            ]
                        )
                read' "-129/32" @?= Right (Number (-129 % 32))
                read' "($eq a)" @?= Left [([], Arity)]
                read' "($if ($lt a 0))" @?= Right (Apply If [Compare Lt (ref "a") (Number 0)])
                read' "($if ($lt a 0) a)" @?= Right (Apply If [Compare Lt (ref "a") (Number 0), ref "a"])
                map read' ["($if)", "($if ($lt a 0) 1 2 3)"] @?= [Left [([], Arity)], Left [([], Arity)]]
                read' "($add ($eq a b) c)"
                    @?= Right (Apply Add [Compare Eq (ref "a") (ref "b"), ref "c"])
            , testCase "the first token is the operator or relation, and only it is" $ do
                let read' t = either (const (Left [])) readExpr (readSExpr t)
                read' "($add a $x)" @?= Left [([TermStep "$add" 1], Syntax)]
                read' "($add a $neg)" @?= Left [([TermStep "$add" 1], Syntax)]
                read' "($foo a)" @?= Left [([], Syntax)]
                read' "(add a b)" @?= Left [([], Syntax)]
                read' "(foo $x)" @?= Left [([], Syntax), ([TermStep "foo" 0], Syntax)]
                read' "$add" @?= Left [([], Syntax)]
                read' "($max max div)" @?= Right (Apply Max [ref "max", ref "div"])
                read' "($div div 2)" @?= Right (Apply Div [ref "div", Number 2])
                read' "($add if 1)" @?= Left [([TermStep "$add" 0], ReservedName)]
            ]
        ]
  where
    ref t = either (error . show) Ref (mkName t)
    unhead h = \case
        List (_ : args) -> List (Atom h : args)
        other -> other

roundTrip :: Property
roundTrip = forAll genExpr $ \e ->
    checkCoverage
        . cover 30 (isApply e) "an operator"
        . cover 10 (hasCompare e) "a relation"
        $ readExpr (exprSExpr e) === Right e
  where
    isApply = \case
        Apply _ _ -> True
        _ -> False
    hasCompare = \case
        Compare{} -> True
        Apply _ args -> any hasCompare args
        _ -> False

-- | Replacing one argument by a bad token is reported at that argument's path, and only there.
replaced :: Gen Text -> Code -> Property
replaced token code = forAll genExpr $ \e ->
    let s = exprSExpr e
     in forAll (elements (leafPaths s)) $ \p -> forAll token $ \t ->
            readExpr (modifyAt p (const (Atom t)) s) === Left [(tagged s p, code)]

-- | One argument too many for an exact arity or a range, or too few for a least one.
wrongArity :: Property
wrongArity = forAll genApplied $ \e ->
    let s = exprSExpr e
     in forAll (elements (listPaths s)) $ \p ->
            let s' = modifyAt p breakArity s
             in isRight (readExpr s) .&&. readExpr s' === Left [(tagged s p, Arity)]
  where
    breakArity = \case
        List (h@(Atom w) : args)
            | Just (AtLeast _) <- arityOf w, a : _ <- args -> List [h, a]
            | Just (Between _ hi) <- arityOf w -> List (h : args <> replicate (hi + 1 - length args) (Atom "1"))
            | otherwise -> List (h : args <> [Atom "1"])
        other -> other
    arityOf w =
        lookup w $
            [(operatorWord o, operatorArity o) | o <- [minBound ..]]
                <> [(relationWord r, Exactly 2) | r <- [minBound ..]]
