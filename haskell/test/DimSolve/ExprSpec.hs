-- | Tests of "DimSolve.Expr".
module DimSolve.ExprSpec (tests, genExpr, genName, tagged) where

import Data.Either (isRight)
import Data.Ratio (denominator, (%))
import Data.Text (Text)
import Data.Text qualified as T
import Data.Text.Encoding (encodeUtf8)
import DimSolve.Diagnostic (Code (..))
import DimSolve.Expr
import DimSolve.Out (exprOut, renderExpr, renderOut)
import DimSolve.Path (TermStep (..))
import DimSolve.Profile (Level (..))
import DimSolve.Yaml (Entry (..), Mark (..), Node (..), Scalar (..), Value (..), readYaml)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    arbitrary,
    checkCoverage,
    chooseInt,
    chooseInteger,
    counterexample,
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
genApplied = genExpr `suchThat` (not . null . listPaths)

-- | The term path of every sub-term, the whole included, as argument indices.
termPaths :: Expr -> [[Int]]
termPaths e = [] : [i : p | (i, a) <- zip [0 ..] (argumentsOf e), p <- termPaths a]

-- | A term's arguments, or none for an atom.
argumentsOf :: Expr -> [Expr]
argumentsOf = \case
    Apply _ args -> args
    Compare _ l r -> [l, r]
    _ -> []

-- | A term's operator or relation, as written, or none for an atom.
headOf :: Expr -> Maybe Text
headOf = \case
    Apply op _ -> Just (operatorWord op)
    Compare rel _ _ -> Just (relationWord rel)
    _ -> Nothing

-- | The sub-term at argument indices.
subTerm :: [Int] -> Expr -> Maybe Expr
subTerm [] e = Just e
subTerm (i : is) e = case drop i (argumentsOf e) of
    a : _ | i >= 0 -> subTerm is a
    _ -> Nothing

-- | The paths of the atoms: every leaf but the operators.
leafPaths :: Expr -> [[Int]]
leafPaths e = [p | p <- termPaths e, Just a <- [subTerm p e], null (headOf a)]

-- | The paths of the terms.
listPaths :: Expr -> [[Int]]
listPaths e = [p | p <- termPaths e, Just a <- [subTerm p e], not (null (headOf a))]

{- | The term path that argument indices give into an expression, each step
named by its term's operator or relation.
-}
tagged :: Expr -> [Int] -> [TermStep]
tagged e = \case
    [] -> []
    i : is
        | Just w <- headOf e, a : _ <- drop i (argumentsOf e) -> TermStep w i : tagged a is
        | otherwise -> error "tagged: no term at these indices"

-- | A YAML node, at no position in particular.
yamlNode :: Value -> Node
yamlNode = Node (Mark 1 1)

-- | A YAML document's node, or an error.
yaml :: Text -> Node
yaml = either (error . show) id . readYaml . encodeUtf8

-- | An expression as written in a result, read back as YAML.
exprNode :: Expr -> Node
exprNode = yaml . renderOut . exprOut

-- | Changes the YAML node at a term path: argument @i@ is the list's item @i + 1@.
modifyAt :: [Int] -> (Node -> Node) -> Node -> Node
modifyAt [] f n = f n
modifyAt (i : is) f n = case nodeValue n of
    Sequence (h : args) -> n{nodeValue = Sequence (h : zipWith at [0 ..] args)}
      where
        at j a = if j == i then modifyAt is f a else a
    _ -> n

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
            [ testProperty "reading an expression written as YAML gives it back" roundTrip
            , testProperty "and so does reading it written in a flow map" $
                forAll genExpr $ \e ->
                    counterexample (T.unpack (renderExpr e)) $
                        case nodeValue (yaml ("{e: " <> renderExpr e <> "}")) of
                            Mapping [Entry _ _ n] -> readExpr n === Right e
                            other -> counterexample (show other) False
            , testProperty "a reserved word, a bool or a null as an argument is reserved_name, at its path" $
                replaced
                    ( elements
                        (map (Scalar . YStr) ["if", "true", "off", "class", "type"] <> [Scalar (YBool True), Scalar YNull])
                    )
                    ReservedName
            , testProperty "a string that is no atom, or a float, is syntax, at its path" $
                replaced
                    ( elements
                        ( map
                            (Scalar . YStr)
                            [ "1.5"
                            , "007"
                            , "a-b"
                            , "a b"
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
                            , "($add a b)"
                            , "[$add, a, b]"
                            ]
                            <> [Scalar (YFloat "1.5"), Scalar (YFloat ".inf")]
                        )
                    )
                    Syntax
            , testProperty "a map as an argument is wrong_kind, at its path" $
                replaced (pure (Mapping [Entry (Mark 1 1) (YStr "b") (yamlNode (Scalar (YInt 1)))])) WrongKind
            , testProperty "a wrong number of arguments is arity, at the list's path" wrongArity
            , testProperty "a list headed by no operator is syntax, at its path, with nothing inside checked" $
                forAll genApplied $ \e ->
                    forAll (elements (listPaths e)) $ \p ->
                        forAll (elements badHeads) $ \h ->
                            readExpr (modifyAt p (unhead h) (exprNode e)) === Left [(tagged e p, Syntax)]
            , testProperty "an empty list is syntax, at its path" $
                forAll genExpr $ \e ->
                    forAll (elements (termPaths e)) $ \p ->
                        readExpr (modifyAt p (const (yamlNode (Sequence []))) (exprNode e)) === Left [(tagged e p, Syntax)]
            , testCase "the spec's examples" $ do
                let read' = readExpr . yaml
                read' "[$le, [$mul, area, c], 1048576]"
                    @?= Right (Compare Le (Apply Mul [ref "area", ref "c"]) (Number 1048576))
                read' "[$if, [$lt, offset, 0], [$add, pad, [$neg, offset]], pad]"
                    @?= Right
                        ( Apply
                            If
                            [ Compare Lt (ref "offset") (Number 0)
                            , Apply Add [ref "pad", Apply Neg [ref "offset"]]
                            , ref "pad"
                            ]
                        )
                read' "-129/32" @?= Right (Number (-129 % 32))
                read' "\"7\"" @?= Right (Number 7)
                read' "[$eq, a]" @?= Left [([], Arity)]
                read' "[$if, [$lt, a, 0]]" @?= Right (Apply If [Compare Lt (ref "a") (Number 0)])
                read' "[$if, [$lt, a, 0], a]" @?= Right (Apply If [Compare Lt (ref "a") (Number 0), ref "a"])
                map read' ["[$if]", "[$if, [$lt, a, 0], 1, 2, 3]"] @?= [Left [([], Arity)], Left [([], Arity)]]
                read' "[$add, [$eq, a, b], c]"
                    @?= Right (Apply Add [Compare Eq (ref "a") (ref "b"), ref "c"])
                read' "[$neg, a, off]" @?= Left [([], Arity), ([TermStep "$neg" 1], ReservedName)]
            , testCase "the first item is the operator or relation, and only it is" $ do
                let read' = readExpr . yaml
                read' "[$add, a, $x]" @?= Left [([TermStep "$add" 1], Syntax)]
                read' "[$add, a, $neg]" @?= Left [([TermStep "$add" 1], Syntax)]
                read' "$add" @?= Left [([], Syntax)]
                read' "[$max, max, div]" @?= Right (Apply Max [ref "max", ref "div"])
                read' "[$div, div, 2]" @?= Right (Apply Div [ref "div", Number 2])
                read' "[$add, if, 1]" @?= Left [([TermStep "$add" 0], ReservedName)]
                read' "[\"$add\", a, \"1/2\"]" @?= Right (Apply Add [ref "a", Number (1 % 2)])
            , testCase "a list headed by no operator is syntax, with nothing inside it checked" $
                map
                    (readExpr . yaml)
                    [ "[foo, $x]"
                    , "[]"
                    , "[[$neg, a], b]"
                    , "[$foo, a]"
                    , "[add, a, b]"
                    , "[1, a]"
                    , "[{b: 1}, a]"
                    , "[true, $x]"
                    ]
                    @?= replicate 8 (Left [([], Syntax)])
            , testCase "S-expression text is a string that is no atom" $
                map (readExpr . yaml) ["($add a b)", "\"($add a b)\"", "[$add, a, ($neg b)]"]
                    @?= [Left [([], Syntax)], Left [([], Syntax)], Left [([TermStep "$add" 1], Syntax)]]
            , testCase "each argument is an expression position of its own" $ do
                let read' = readExpr . yaml
                read' "[$add, a, {b: 1}]" @?= Left [([TermStep "$add" 1], WrongKind)]
                read' "[$add, a, 1.5]" @?= Left [([TermStep "$add" 1], Syntax)]
                read' "[$add, a, true]" @?= Left [([TermStep "$add" 1], ReservedName)]
                read' "[$add, a, ~]" @?= Left [([TermStep "$add" 1], ReservedName)]
                read' "[$add, a, 18014398509481984/2]" @?= Left [([TermStep "$add" 1], Bound)]
                read' "{b: 1}" @?= Left [([], WrongKind)]
                read' "1.5" @?= Left [([], Syntax)]
                read' "false" @?= Left [([], ReservedName)]
            ]
        ]
  where
    ref t = either (error . show) Ref (mkName t)
    unhead h n = case nodeValue n of
        Sequence (_ : args) -> n{nodeValue = Sequence (h : args <> [yamlNode (Scalar (YStr "$x")), yamlNode (Scalar YNull)])}
        _ -> n
    badHeads =
        map (yamlNode . Scalar . YStr) ["f", "add", "max", "if", "1", "$foo", "$x", "+", "($add a b)"]
            <> map
                yamlNode
                [ Scalar (YInt 1)
                , Scalar (YBool True)
                , Sequence [yamlNode (Scalar (YStr "$neg")), yamlNode (Scalar (YStr "a"))]
                , Mapping []
                ]

roundTrip :: Property
roundTrip = forAll genExpr $ \e ->
    checkCoverage
        . cover 30 (isApply e) "an operator"
        . cover 10 (hasCompare e) "a relation"
        . cover 10 (hasFraction e) "a number that is not an integer"
        $ readExpr (exprNode e) === Right e
  where
    isApply = \case
        Apply _ _ -> True
        _ -> False
    hasCompare = \case
        Compare{} -> True
        Apply _ args -> any hasCompare args
        _ -> False
    hasFraction = \case
        Number q -> denominator q /= 1
        x -> any hasFraction (argumentsOf x)

-- | Replacing one argument by a bad node is reported at that argument's path, and only there.
replaced :: Gen Value -> Code -> Property
replaced bad code = forAll genExpr $ \e ->
    forAll (elements (leafPaths e)) $ \p -> forAll bad $ \v ->
        readExpr (modifyAt p (const (yamlNode v)) (exprNode e)) === Left [(tagged e p, code)]

-- | One argument too many for an exact arity or a range, or too few for a least one.
wrongArity :: Property
wrongArity = forAll genApplied $ \e ->
    forAll (elements (listPaths e)) $ \p ->
        let n = modifyAt p breakArity (exprNode e)
         in isRight (readExpr (exprNode e)) .&&. readExpr n === Left [(tagged e p, Arity)]
  where
    breakArity n = case nodeValue n of
        Sequence (h@(Node _ (Scalar (YStr w))) : args)
            | Just (AtLeast _) <- arityOf w, a : _ <- args -> n{nodeValue = Sequence [h, a]}
            | Just (Between _ hi) <- arityOf w ->
                n{nodeValue = Sequence (h : args <> replicate (hi + 1 - length args) one)}
            | otherwise -> n{nodeValue = Sequence (h : args <> [one])}
        _ -> n
    one = yamlNode (Scalar (YInt 1))
    arityOf w =
        lookup w $
            [(operatorWord o, operatorArity o) | o <- [minBound ..]]
                <> [(relationWord r, Exactly 2) | r <- [minBound ..]]
