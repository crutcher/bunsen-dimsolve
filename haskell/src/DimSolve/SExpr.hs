{- |
Module      : DimSolve.SExpr
Description : S-expression text: the reader, the printer, and sub-expressions by index

Expressions are written as S-expression text inside YAML strings
(@spec/format.md@, Expressions). This module reads that text into a plain
tree, and writes a tree back. It knows nothing of operators, numbers or names:
it only finds the tokens and the nesting. Classifying atoms as operators,
numbers or names is the read stage's work.

The tokens are @(@, @)@, and __atoms__: maximal runs of any other characters,
separated by whitespace.

>>> readSExpr "($add ($mul h_win tile) 2)"
Right (List [Atom "$add",List [Atom "$mul",Atom "h_win",Atom "tile"],Atom "2"])
>>> renderSExpr <$> readSExpr "  ($add\n ($mul  h_win tile)   2 ) "
Right "($add ($mul h_win tile) 2)"
-}
module DimSolve.SExpr (
    -- * Trees
    SExpr (..),

    -- * Reading
    readSExpr,
    SExprError (..),
    SExprErrorKind (..),

    -- * Writing
    renderSExpr,

    -- * Term paths
    subTerm,
) where

import Data.Char (isSpace)
import Data.Text (Text)
import Data.Text qualified as T

-- | An S-expression: an atom, or a list of S-expressions.
data SExpr
    = -- | A token other than a parenthesis.
      Atom Text
    | -- | A parenthesized list. 'readSExpr' never gives an empty one.
      List [SExpr]
    deriving stock (Eq, Ord, Show)

-- | Why 'readSExpr' refused a text, and where.
data SExprError = SExprError
    { errorOffset :: Int
    -- ^ The character offset, from 0, of the token at fault, or of the text's end.
    , errorKind :: SExprErrorKind
    -- ^ What is wrong there.
    }
    deriving stock (Eq, Show)

-- | The ways S-expression text can be malformed.
data SExprErrorKind
    = -- | The text holds no token at all.
      EmptyText
    | -- | A @(@ with no matching @)@. The offset is the @(@'s.
      UnclosedList
    | -- | A @)@ with no matching @(@.
      UnexpectedClose
    | -- | @()@: a list with no operator. The offset is the @(@'s.
      EmptyList
    | -- | More text after one complete expression. The offset is its first token's.
      TrailingText
    deriving stock (Eq, Ord, Show, Enum, Bounded)

data Token
    = Open Int
    | Close Int
    | Word Int Text

tokenOffset :: Token -> Int
tokenOffset = \case
    Open o -> o
    Close o -> o
    Word o _ -> o

tokenize :: Text -> [Token]
tokenize = go 0
  where
    go o t = case T.uncons t of
        Nothing -> []
        Just (c, rest)
            | isSpace c -> go (o + 1) rest
            | c == '(' -> Open o : go (o + 1) rest
            | c == ')' -> Close o : go (o + 1) rest
            | otherwise ->
                let (w, rest') = T.break isDelimiter t
                 in Word o w : go (o + T.length w) rest'
    isDelimiter c = isSpace c || c == '(' || c == ')'

{- | Reads exactly one S-expression, with any whitespace around and between its
tokens.

==== __Errors__

Gives an 'SExprError' naming the first fault, as an 'SExprErrorKind' and the
character offset of the token it is at.

>>> readSExpr "($add a"
Left (SExprError {errorOffset = 0, errorKind = UnclosedList})
>>> readSExpr "a b"
Left (SExprError {errorOffset = 2, errorKind = TrailingText})
>>> readSExpr "($add a ())"
Left (SExprError {errorOffset = 8, errorKind = EmptyList})
-}
readSExpr :: Text -> Either SExprError SExpr
readSExpr text = case tokenize text of
    [] -> Left (SExprError (T.length text) EmptyText)
    tokens -> do
        (e, rest) <- expr tokens
        case rest of
            [] -> Right e
            t : _ -> Left (SExprError (tokenOffset t) TrailingText)
  where
    end = T.length text
    expr = \case
        [] -> Left (SExprError end EmptyText)
        Word _ w : ts -> Right (Atom w, ts)
        Close o : _ -> Left (SExprError o UnexpectedClose)
        Open o : ts -> list o [] ts
    list o acc = \case
        [] -> Left (SExprError o UnclosedList)
        Close _ : ts
            | null acc -> Left (SExprError o EmptyList)
            | otherwise -> Right (List (reverse acc), ts)
        ts -> do
            (e, ts') <- expr ts
            list o (e : acc) ts'

{- | Writes an S-expression in canonical form: one space between the items of a
list, and none inside its parentheses. For every tree 'readSExpr' can give,
reading the result gives the tree back.

>>> renderSExpr (List [Atom "$mul", Atom "c", Atom "8"])
"($mul c 8)"
-}
renderSExpr :: SExpr -> Text
renderSExpr = \case
    Atom a -> a
    List xs -> "(" <> T.unwords (map renderSExpr xs) <> ")"

{- | The sub-expression that argument indices lead to: the index of each step of
a term path (@spec/format.md@, Paths), counted from 0, with the operator, the
list's first item, not counted. Gives 'Nothing' when a step leaves the tree.

>>> let e = either (error . show) id (readSExpr "($add ($mul h_win tile) 2)")
>>> renderSExpr <$> subTerm [0] e
Just "($mul h_win tile)"
>>> renderSExpr <$> subTerm [0, 1] e
Just "tile"
>>> subTerm [2] e
Nothing
-}
subTerm :: [Int] -> SExpr -> Maybe SExpr
subTerm [] e = Just e
subTerm (i : is) e = case e of
    List (_ : args) | i >= 0, (a : _) <- drop i args -> subTerm is a
    _ -> Nothing
