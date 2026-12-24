-- | Tests of "DimSolve.SExpr".
module DimSolve.SExprSpec (tests, genSExpr) where

import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.SExpr
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))
import Test.Tasty.QuickCheck (
    Gen,
    Property,
    checkCoverage,
    choose,
    cover,
    elements,
    forAll,
    listOf,
    listOf1,
    oneof,
    resize,
    sized,
    testProperty,
    vectorOf,
    (===),
 )

-- | Any atom: a non-empty run of characters that are neither whitespace nor a parenthesis.
genAtom :: Gen Text
genAtom = T.pack <$> listOf1 (elements (['a' .. 'z'] <> ['0' .. '9'] <> "_$+-*/^=<>.:#"))

-- | Any S-expression 'readSExpr' can give: atoms, and lists with at least one item.
genSExpr :: Gen SExpr
genSExpr = sized go
  where
    go n
        | n <= 1 = Atom <$> genAtom
        | otherwise =
            oneof
                [ Atom <$> genAtom
                , do
                    k <- choose (1, 4)
                    List <$> vectorOf k (go (n `div` (k + 1)))
                ]

{- | The text of an S-expression, with any whitespace a writer might use: at
least one blank between two atoms, and any number elsewhere.
-}
genLayout :: SExpr -> Gen Text
genLayout e = do
    before <- blanks
    body <- go e
    after <- blanks
    pure (before <> body <> after)
  where
    go = \case
        Atom a -> pure a
        List xs -> do
            items <- mapM go xs
            gaps <- mapM (const blanks1) (drop 1 xs)
            open <- blanks
            close <- blanks
            pure ("(" <> open <> T.concat (zipWith (<>) items (gaps <> [""])) <> close <> ")")
    blanks = T.pack <$> listOf (elements " \t\n\r")
    blanks1 = (<>) <$> (T.singleton <$> elements " \t\n") <*> blanks

-- | Every term path within an expression, the empty path included.
termPaths :: SExpr -> [[Int]]
termPaths = \case
    Atom _ -> [[]]
    List [] -> [[]]
    List (_ : args) -> [] : [i : p | (i, a) <- zip [0 ..] args, p <- termPaths a]

-- | The tests.
tests :: TestTree
tests =
    testGroup
        "DimSolve.SExpr"
        [ testGroup
            "reading and writing"
            [ testProperty "readSExpr reads what renderSExpr writes" $
                forAll genSExpr $
                    \e -> readSExpr (renderSExpr e) === Right e
            , testProperty "whitespace between and around tokens doesn't matter" layoutIrrelevant
            , testCase "the spec's examples" $ do
                readSExpr "b" @?= Right (Atom "b")
                readSExpr "10" @?= Right (Atom "10")
                readSExpr "($mul c 8)" @?= Right (List [Atom "$mul", Atom "c", Atom "8"])
                readSExpr "($le ($mul area c) 1048576)"
                    @?= Right
                        (List [Atom "$le", List [Atom "$mul", Atom "area", Atom "c"], Atom "1048576"])
            , testCase "an atom is any run of other characters" $
                readSExpr "(a#b c:d)" @?= Right (List [Atom "a#b", Atom "c:d"])
            ]
        , testGroup
            "errors"
            [ testCase "each kind, at its offset" $ do
                readSExpr "" @?= Left (SExprError 0 EmptyText)
                readSExpr "   " @?= Left (SExprError 3 EmptyText)
                readSExpr "($add a (b c)" @?= Left (SExprError 0 UnclosedList)
                readSExpr "($add a) )" @?= Left (SExprError 9 TrailingText)
                readSExpr ")" @?= Left (SExprError 0 UnexpectedClose)
                readSExpr "($add a ())" @?= Left (SExprError 8 EmptyList)
                readSExpr "a b" @?= Left (SExprError 2 TrailingText)
            , testProperty "an unmatched ( is unclosed, at its own offset" $
                forAll genSExpr $ \e ->
                    readSExpr ("(" <> renderSExpr e) === Left (SExprError 0 UnclosedList)
            , testProperty "a leading ) is unexpected" $
                forAll genSExpr $ \e ->
                    readSExpr (")" <> renderSExpr e) === Left (SExprError 0 UnexpectedClose)
            , testProperty "a second expression is trailing text, at its offset" $
                forAll genSExpr $ \e -> forAll genSExpr $ \f ->
                    let t = renderSExpr e
                     in readSExpr (t <> " " <> renderSExpr f)
                            === Left (SExprError (T.length t + 1) TrailingText)
            ]
        , testGroup
            "term paths"
            [ testCase "the spec's example" $ do
                let e = List [Atom "$add", List [Atom "$mul", Atom "h_win", Atom "tile"], Atom "2"]
                subTerm [] e @?= Just e
                subTerm [0] e @?= Just (List [Atom "$mul", Atom "h_win", Atom "tile"])
                subTerm [0, 1] e @?= Just (Atom "tile")
                subTerm [1] e @?= Just (Atom "2")
                subTerm [2] e @?= Nothing
                subTerm [-1] e @?= Nothing
                subTerm [0, 0, 0] e @?= Nothing
            , testProperty "every path within an expression reaches a sub-expression" $
                forAll genSExpr $
                    \e -> all (\p -> subTerm p e /= Nothing) (termPaths e)
            , testProperty "paths compose" $
                forAll genSExpr $ \e ->
                    and
                        [ subTerm (p <> q) e == (subTerm p e >>= subTerm q)
                        | p <- termPaths e
                        , Just s <- [subTerm p e]
                        , q <- termPaths s
                        ]
            ]
        ]

-- | Any layout of an expression's tokens reads to the expression.
layoutIrrelevant :: Property
layoutIrrelevant = forAll (resize 20 genSExpr) $ \e -> forAll (genLayout e) $ \t ->
    checkCoverage
        . cover 30 (isList e) "a list"
        . cover 30 (T.any (`elem` ("\t\n\r" :: String)) t) "tabs or newlines"
        $ readSExpr t === Right e
  where
    isList = \case
        List _ -> True
        Atom _ -> False
