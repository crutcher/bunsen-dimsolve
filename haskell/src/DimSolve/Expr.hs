{- |
Module      : DimSolve.Expr
Description : Surface expressions: names, operators, relations, and reading them from S-expressions

An expression, as a case writes it (@spec/format.md@, Expressions): a
number, a name, an operator applied to its arguments, or a relation between two
expressions. This is the read stage's view. It knows each operator's spelling,
arity and level, but not what a name refers to, nor whether a relation stands
where a relation may stand: those are the resolve stage's.

'readExpr' turns the plain tree of "DimSolve.SExpr" into an 'Expr', and reports
every malformed term by its term path (@spec/format.md@, Reading a case).

>>> let e = either (error . show) id (readSExpr "(+ (* h_win tile) 2)")
>>> readExpr e
Right (Apply Add [Apply Mul [Ref (Name "h_win"),Ref (Name "tile")],Number (2 % 1)])
>>> renderSExpr . exprSExpr <$> readExpr e
Right "(+ (* h_win tile) 2)"
-}
module DimSolve.Expr (
    -- * Names
    Name,
    nameText,
    mkName,
    NameError (..),
    isReserved,

    -- * Operators and relations
    Operator (..),
    operatorWord,
    Relation (..),
    relationWord,
    negated,
    Arity (..),
    operatorArity,
    operatorLevel,
    relationLevel,

    -- * Expressions
    Expr (..),
    readExpr,
    exprSExpr,
    expandIf,
) where

import Data.Char (isAsciiLower, isDigit)
import Data.Either (partitionEithers)
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Diagnostic (Code (..))
import DimSolve.Number (isBounded, parseNumber, renderNumber)
import DimSolve.Path (TermStep (..))
import DimSolve.Profile (Level (..))
import DimSolve.SExpr (SExpr (..))

{- $setup
>>> import Data.Ratio ((%))
>>> import DimSolve.SExpr (SExpr (..), readSExpr, renderSExpr)
-}

{- | A name: of a parameter, a variable, a sym, a shape, a rule, an instance, a
case. It follows the @name@ grammar, and is not a reserved word.
-}
newtype Name = Name Text
    deriving stock (Eq, Ord, Show)

-- | A name's text.
nameText :: Name -> Text
nameText (Name t) = t

-- | Why a text is not a name.
data NameError
    = -- | It does not follow the @name@ grammar, lowercase snake_case: @[a-z] [a-z0-9]* ('_' [a-z0-9]+)*@.
      NotAName
    | -- | It is a reserved word ('isReserved').
      ReservedWord
    deriving stock (Eq, Show)

{- | A name, if the text is one.

>>> map (fmap nameText . mkName) ["h_win", "x2", "n"]
[Right "h_win",Right "x2",Right "n"]
>>> map mkName ["2x", "a-b", "H", "_p", "a__b", "c_", "Off"]
[Left NotAName,Left NotAName,Left NotAName,Left NotAName,Left NotAName,Left NotAName,Left NotAName]
>>> map mkName ["div", "off", "class", "type"]
[Left ReservedWord,Left ReservedWord,Left ReservedWord,Left ReservedWord]
-}
mkName :: Text -> Either NameError Name
mkName t = case T.uncons t of
    Just (c, _)
        | isAsciiLower c
        , all wordOk (T.splitOn "_" t) ->
            if isReserved t then Left ReservedWord else Right (Name t)
    _ -> Left NotAName
  where
    -- Each run between single underscores is non-empty, of lowercase letters and digits.
    wordOk w = not (T.null w) && T.all (\x -> isAsciiLower x || isDigit x) w

{- | Whether a word is reserved: an operator word, a Python keyword, hard or
soft, that the grammar allows, or a word that a YAML reader may read as other
than a string (@spec/format.md@, Reserved names).
-}
isReserved :: Text -> Bool
isReserved t =
    t `elem` map operatorWord [Neg, Div, Mod, Floor, Ceil, Min, Max, Abs, If]
        || t `elem` pythonKeywords
        || t `elem` ["true", "false", "null", "yes", "no", "on", "off"]
  where
    pythonKeywords =
        [ "and"
        , "as"
        , "assert"
        , "async"
        , "await"
        , "break"
        , "case"
        , "class"
        , "continue"
        , "def"
        , "del"
        , "elif"
        , "else"
        , "except"
        , "finally"
        , "for"
        , "from"
        , "global"
        , "if"
        , "import"
        , "in"
        , "is"
        , "lambda"
        , "match"
        , "nonlocal"
        , "not"
        , "or"
        , "pass"
        , "raise"
        , "return"
        , "try"
        , "type"
        , "while"
        , "with"
        , "yield"
        ]

-- | The operators.
data Operator
    = -- | @+@: the sum of all its arguments.
      Add
    | -- | @*@: the product of all its arguments.
      Mul
    | -- | @-@: the difference.
      Sub
    | -- | @neg@: negation.
      Neg
    | -- | @/@: exact division.
      Quot
    | -- | @div@: the floored quotient.
      Div
    | -- | @mod@: the floored remainder.
      Mod
    | -- | @floor@: rounding down to an integer.
      Floor
    | -- | @ceil@: rounding up to an integer.
      Ceil
    | -- | @min@: the least of its arguments.
      Min
    | -- | @max@: the greatest of its arguments.
      Max
    | -- | @abs@: the absolute value.
      Abs
    | -- | @if@: @(if relation then else)@.
      If
    | -- | @^@: power.
      Pow
    deriving stock (Eq, Ord, Show, Enum, Bounded)

-- | An operator's spelling.
operatorWord :: Operator -> Text
operatorWord = \case
    Add -> "+"
    Mul -> "*"
    Sub -> "-"
    Neg -> "neg"
    Quot -> "/"
    Div -> "div"
    Mod -> "mod"
    Floor -> "floor"
    Ceil -> "ceil"
    Min -> "min"
    Max -> "max"
    Abs -> "abs"
    If -> "if"
    Pow -> "^"

-- | The relations, which compare two expressions.
data Relation
    = -- | @=@
      Eq
    | -- | @<@
      Lt
    | -- | @<=@
      Le
    | -- | @>@
      Gt
    | -- | @>=@
      Ge
    | -- | @!=@
      Ne
    deriving stock (Eq, Ord, Show, Enum, Bounded)

-- | A relation's spelling.
relationWord :: Relation -> Text
relationWord = \case
    Eq -> "="
    Lt -> "<"
    Le -> "<="
    Gt -> ">"
    Ge -> ">="
    Ne -> "!="

{- | The relation that holds exactly when this one doesn't: it swaps @=@ and
@!=@, @<@ and @>=@, and @>@ and @<=@.

>>> map (relationWord . negated) [minBound ..]
["!=",">=",">","<=","<","="]
-}
negated :: Relation -> Relation
negated = \case
    Eq -> Ne
    Lt -> Ge
    Le -> Gt
    Gt -> Le
    Ge -> Lt
    Ne -> Eq

-- | How many arguments an operator takes.
data Arity
    = -- | Exactly this many.
      Exactly Int
    | -- | This many or more.
      AtLeast Int
    | -- | From the first number to the second, both included.
      Between Int Int
    deriving stock (Eq, Show)

-- | An operator's arity. A relation takes exactly two.
operatorArity :: Operator -> Arity
operatorArity = \case
    Add -> AtLeast 2
    Mul -> AtLeast 2
    Min -> AtLeast 2
    Max -> AtLeast 2
    Neg -> Exactly 1
    Floor -> Exactly 1
    Ceil -> Exactly 1
    Abs -> Exactly 1
    If -> Between 1 3
    _ -> Exactly 2

-- | The level that admits an operator (@spec/levels.md@).
operatorLevel :: Operator -> Level
operatorLevel = \case
    Div -> L3
    Mod -> L3
    Floor -> L3
    Ceil -> L3
    Min -> L4
    Max -> L4
    Abs -> L4
    If -> L4
    Pow -> L5
    _ -> L0

-- | The level that admits a relation.
relationLevel :: Relation -> Level
relationLevel = \case
    Eq -> L0
    _ -> L4

-- | An expression, as written.
data Expr
    = -- | A number.
      Number Rational
    | -- | A name.
      Ref Name
    | -- | An operator and its arguments, in order.
      Apply Operator [Expr]
    | -- | A relation and its two sides.
      Compare Relation Expr Expr
    deriving stock (Eq, Show)

{- | Reads an S-expression as an expression. Gives every problem in it, each with
its term path: one 'TermStep' for each list it steps into, naming the list's first
token as written and the argument's index, the operator not counted.

* A token that is neither a number atom nor a name: 'Syntax', at its path.
* A number atom past the bound, once reduced ("DimSolve.Number".'isBounded'):
  'Bound', at its path.
* A reserved word as an argument: 'ReservedName', at its path.
* A list whose first item is not an operator or a relation: 'Syntax', at the
  list's path. When that item is itself a list, nothing inside the list is
  checked, since a step into it would have no token to name.
* An operator or a relation with the wrong number of arguments: 'Arity', at the
  list's path.

>>> readExpr (List [Atom "+", Atom "a"])
Left [([],Arity)]
>>> readExpr (List [Atom "*", Atom "1.5", List [Atom "neg", Atom "off"], List [Atom "f", Atom "x"]])
Left [([TermStep {stepOp = "*", stepIndex = 0}],Syntax),([TermStep {stepOp = "*", stepIndex = 1},TermStep {stepOp = "neg", stepIndex = 0}],ReservedName),([TermStep {stepOp = "*", stepIndex = 2}],Syntax)]
>>> readExpr (List [Atom "+", Atom "18014398509481982/2", Atom "1/9007199254740992"])
Left [([TermStep {stepOp = "+", stepIndex = 1}],Bound)]
>>> readExpr (List [List [Atom "+", Atom "a"], Atom "true"])
Left [([],Syntax)]
-}
readExpr :: SExpr -> Either [([TermStep], Code)] Expr
readExpr = go
  where
    go = \case
        Atom t -> atom t
        List [] -> Left [([], Syntax)]
        List (List _ : _) -> Left [([], Syntax)]
        List (headItem : args) ->
            let read' = arguments (headWord headItem) args
             in case headItem of
                    Atom w
                        | Just op <- lookup w operators ->
                            withArity (operatorArity op) args (Apply op <$> read')
                        | Just rel <- lookup w relations ->
                            withArity (Exactly 2) args $
                                read' >>= \case
                                    [l, r] -> Right (Compare rel l r)
                                    -- Not reached: withArity has refused any other count.
                                    _ -> Left []
                    _ -> Left (([], Syntax) : problems read')
    headWord = \case
        Atom w -> w
        -- Not reached: a list whose first item is a list is refused above.
        List _ -> ""
    arguments w args = case partitionEithers (zipWith (argument w) [0 :: Int ..] args) of
        ([], es) -> Right es
        (ps, _) -> Left (concat ps)
    argument w i e = either (Left . map (\(p, c) -> (TermStep w i : p, c))) Right (go e)
    withArity a args r
        | fits a (length args) = r
        | otherwise = Left (([], Arity) : problems r)
    problems = either id (const [])
    fits a n = case a of
        Exactly k -> n == k
        AtLeast k -> n >= k
        Between lo hi -> lo <= n && n <= hi
    atom t
        | Just q <- parseNumber t = if isBounded q then Right (Number q) else Left [([], Bound)]
        | otherwise = case mkName t of
            Right n -> Right (Ref n)
            Left ReservedWord -> Left [([], ReservedName)]
            Left NotAName -> Left [([], Syntax)]
    operators = [(operatorWord o, o) | o <- [minBound ..]]
    relations = [(relationWord r, r) | r <- [minBound ..]]

{- | Writes an expression back as an S-expression. Reading the result gives the
expression back.

>>> renderSExpr (exprSExpr (Compare Le (Apply Mul [Number 3, Number (-1/2)]) (Number 0)))
"(<= (* 3 -1/2) 0)"
-}
exprSExpr :: Expr -> SExpr
exprSExpr = \case
    Number q -> Atom (renderNumber q)
    Ref n -> Atom (nameText n)
    Apply op args -> List (Atom (operatorWord op) : map exprSExpr args)
    Compare rel l r -> List [Atom (relationWord rel), exprSExpr l, exprSExpr r]

{- | An expression with each short form of @if@ written out: @(if p e)@ is
@(if p e 0)@, and @(if p)@ is @(if p 1 0)@ (@spec/format.md@, Operators).
Resolve expands every expression, so no later stage sees a short form.

>>> let p = Compare Lt (Number 0) (Number 1)
>>> map (renderSExpr . exprSExpr . expandIf) [Apply If [p], Apply If [p, Number 7]]
["(if (< 0 1) 1 0)","(if (< 0 1) 7 0)"]
-}
expandIf :: Expr -> Expr
expandIf = \case
    Apply If [c] -> Apply If [expandIf c, Number 1, Number 0]
    Apply If [c, t] -> Apply If [expandIf c, expandIf t, Number 0]
    Apply op args -> Apply op (map expandIf args)
    Compare rel a b -> Compare rel (expandIf a) (expandIf b)
    e -> e
