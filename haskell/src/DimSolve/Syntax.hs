{- |
Module      : DimSolve.Syntax
Description : The read stage: a problem document, read into its parts

The read stage of @spec/stages.md@: YAML, S-expressions, and the document's
form. It turns a problem document into a 'Problem', or gives its problems: those
with the codes that @spec/format.md@ (Reading a problem) gives to read.

Nothing here knows what a name refers to. A name that is never defined, a
relation where a value is needed, or a membership with both @ge@ and @gt@ reads
without a problem; the resolve stage refuses them.

Every map that holds named things keeps its entries in document order, as a
'Named' list: the order of @let@ matters, and results are written in a
specified order, never a hash order.

>>> let doc = "contract: {for_some: {c: {domain: int}}, accepts: {a: [(* c 8)]}}"
>>> either (error . show) (contractAccepts . problemContract) (readProblem doc)
[(Name "a",[Apply Mul [Ref (Name "c"),Number (8 % 1)]])]
>>> let problems = either (map renderDiagnostic) (const []) . readProblem
>>> problems "contract: {accepts: {a: [(* c)]}, for: 1}"
["contract.accepts.a[0]: arity","contract.for: unknown_key","contract.for_some: missing_key"]
-}
module DimSolve.Syntax (
    -- * Problems
    Problem (..),
    Contract (..),
    Membership (..),
    Definition (..),
    Mode (..),
    Bound (..),
    Case (..),
    Named,

    -- * Reading
    readProblem,
    readProblemNode,
) where

import Data.ByteString (ByteString)
import Data.Maybe (fromMaybe)
import Data.Text (Text)
import Data.Text qualified as T
import DimSolve.Diagnostic
import DimSolve.Expr
import DimSolve.Number (parseNumber)
import DimSolve.Path
import DimSolve.SExpr (readSExpr)
import DimSolve.Yaml (Entry (..), Node (..), Scalar (..), Value (..), readYaml)

{- $setup
>>> import Data.Ratio ((%))
>>> import DimSolve.Diagnostic (renderDiagnostic)
-}

-- | Named things, in document order.
type Named a = [(Name, a)]

-- | A problem: a contract, its instances, and the modes it exercises.
data Problem = Problem
    { problemContract :: Contract
    -- ^ @contract@.
    , problemInstances :: Maybe (Named (Named Rational))
    -- ^ @instances@, if present: each instance's parameter values.
    , problemModes :: Named Mode
    -- ^ @modes@, or none.
    }
    deriving stock (Eq, Show)

-- | A contract.
data Contract = Contract
    { contractParams :: Maybe (Named Membership)
    -- ^ @params@, if present.
    , contractForSome :: Named Membership
    -- ^ @for_some@.
    , contractLet :: Named Definition
    -- ^ @let@, in order, or none.
    , contractRules :: Named Expr
    -- ^ @rules@, or none.
    , contractAccepts :: Named [Expr]
    -- ^ @accepts@: each shape's dims, or none.
    , contractYields :: Named [Expr]
    -- ^ @yields@: each shape's dims, or none.
    }
    deriving stock (Eq, Show)

{- | A membership, as written. Its rules, such as having at most one of @ge@
and @gt@, and its @domain@ being @int@ or @rat@, are the resolve stage's.
-}
data Membership = Membership
    { memberDomain :: Text
    -- ^ @domain@'s word.
    , memberGe :: Maybe Rational
    -- ^ @ge@.
    , memberGt :: Maybe Rational
    -- ^ @gt@.
    , memberLe :: Maybe Rational
    -- ^ @le@.
    , memberLt :: Maybe Rational
    -- ^ @lt@.
    , memberMod :: Maybe Rational
    -- ^ @mod@.
    , memberRem :: Maybe Rational
    -- ^ @rem@.
    , memberLatent :: Maybe Bool
    -- ^ @latent@.
    }
    deriving stock (Eq, Show)

-- | A @let@ entry: its expression, and, in the long form, its membership.
data Definition = Definition
    { definitionBe :: Expr
    -- ^ The expression: the short form's whole, or the long form's @be@.
    , definitionMembership :: Maybe Membership
    -- ^ The long form's membership.
    }
    deriving stock (Eq, Show)

-- | A mode: what it binds, and its cases.
data Mode = Mode
    { modeBound :: Bound
    -- ^ @bound@.
    , modeCases :: Named Case
    -- ^ @cases@, or none.
    }
    deriving stock (Eq, Show)

-- | What a mode binds at call time.
data Bound = Bound
    { boundShapes :: [Name]
    -- ^ @shapes@, or none.
    , boundVariables :: [Name]
    -- ^ @variables@, or none.
    }
    deriving stock (Eq, Show)

-- | A case: its instance, and its given values.
data Case = Case
    { caseInstance :: Maybe Name
    -- ^ @instance@, if named.
    , caseShapes :: Named [Rational]
    -- ^ @shapes@: each given shape's dims, or none.
    , caseVariables :: Named Rational
    -- ^ @variables@: each given variable's value, or none.
    }
    deriving stock (Eq, Show)

{- | Reads a problem document. Gives its problems, in the order results list
them, if it has any.
-}
readProblem :: ByteString -> Either [Diagnostic] Problem
readProblem text = case readYaml text of
    Left _ -> Left [Diagnostic (inDocument docRoot) Yaml]
    Right node -> readProblemNode node

-- | Reads a problem from its YAML tree.
readProblemNode :: Node -> Either [Diagnostic] Problem
readProblemNode node = case problem docRoot node of
    Checked (Left ds) -> Left (sortDiagnostics ds)
    Checked (Right p) -> Right p

{- Reading: an applicative that gathers every problem. A step that needs an
earlier step's result, such as reading a map's keys once it is known to be a
map, uses 'andThen', which stops at that position's first problem. -}

newtype Checked a = Checked (Either [Diagnostic] a)

instance Functor Checked where
    fmap f (Checked r) = Checked (fmap f r)

instance Applicative Checked where
    pure = Checked . Right
    Checked (Left a) <*> Checked (Left b) = Checked (Left (a <> b))
    Checked (Left a) <*> Checked (Right _) = Checked (Left a)
    Checked (Right _) <*> Checked (Left b) = Checked (Left b)
    Checked (Right f) <*> Checked (Right x) = Checked (Right (f x))

andThen :: Checked a -> (a -> Checked b) -> Checked b
andThen (Checked r) k = either (Checked . Left) k r

problemAt :: DocPath -> Code -> Checked a
problemAt path code = Checked (Left [Diagnostic (inDocument path) code])

-- | A reader of the node at a document path.
type Reader a = DocPath -> Node -> Checked a

mapping :: Reader [Entry]
mapping path (Node _ v) = case v of
    Mapping es -> pure es
    _ -> problemAt path WrongKind

sequence' :: Reader [Node]
sequence' path (Node _ v) = case v of
    Sequence ns -> pure ns
    _ -> problemAt path WrongKind

-- | A key's text, for its path. A key that is not a string is written as YAML would.
keyText :: Scalar -> Text
keyText = \case
    YStr t -> t
    YInt i -> T.pack (show i)
    YFloat t -> t
    YBool b -> if b then "true" else "false"
    YNull -> "null"

-- | The entries of a map with fixed keys: each key the format gives it, by name.
data Fields = Fields DocPath [Entry]

record :: [Text] -> (Fields -> Checked a) -> Reader a
record keys k path node =
    mapping path node `andThen` \es ->
        let unknown = [path ./ keyText key | Entry _ key _ <- es, key `notElem` map YStr keys]
         in traverse (`problemAt` UnknownKey) unknown *> k (Fields path es)

field :: Text -> Fields -> Maybe (DocPath, Node)
field k (Fields path es) = case [v | Entry _ key v <- es, key == YStr k] of
    v : _ -> Just (path ./ k, v)
    [] -> Nothing

required :: Text -> Reader a -> Fields -> Checked a
required k r fs = maybe (problemAt (fieldsPath fs ./ k) MissingKey) (uncurry r) (field k fs)

fieldsPath :: Fields -> DocPath
fieldsPath (Fields p _) = p

optional :: Text -> Reader a -> Fields -> Checked (Maybe a)
optional k r fs = traverse (uncurry r) (field k fs)

-- | An optional map or list, empty when absent.
orNone :: Text -> Reader [a] -> Fields -> Checked [a]
orNone k r fs = fromMaybe [] <$> optional k r fs

-- | A map from names to things.
named :: Reader a -> Reader (Named a)
named r path node = mapping path node `andThen` traverse entry
  where
    entry (Entry _ key v) =
        let p = path ./ keyText key
         in (,) <$> nameKey p key <*> r p v

-- | A list of things.
items :: Reader a -> Reader [a]
items r path node = sequence' path node `andThen` (traverse item . zip [0 ..])
  where
    item (i, n) = r (path .! i) n

-- | A name position, as a key.
nameKey :: DocPath -> Scalar -> Checked Name
nameKey path = \case
    YStr t -> case mkName t of
        Right n -> pure n
        Left ReservedWord -> problemAt path ReservedName
        Left NotAName -> problemAt path Syntax
    YBool _ -> problemAt path ReservedName
    YNull -> problemAt path ReservedName
    _ -> problemAt path Syntax

-- | A name position, as a value.
name :: Reader Name
name path (Node _ v) = case v of
    Scalar s -> nameKey path s
    _ -> problemAt path Syntax

-- | A number position.
number :: Reader Rational
number path (Node _ v) = case v of
    Scalar (YInt i) -> pure (fromInteger i)
    Scalar (YStr t) | Just q <- parseNumber t -> pure q
    _ -> problemAt path NotANumber

-- | An expression position.
expression :: Reader Expr
expression path (Node _ v) = case v of
    Scalar (YInt i) -> pure (Number (fromInteger i))
    Scalar (YStr t) -> case readSExpr t of
        Left _ -> problemAt path Syntax
        Right s -> case readExpr s of
            Right e -> pure e
            Left ps -> Checked (Left [Diagnostic (inTerm path p) c | (p, c) <- ps])
    Scalar (YBool _) -> problemAt path ReservedName
    Scalar YNull -> problemAt path ReservedName
    Scalar (YFloat _) -> problemAt path Syntax
    _ -> problemAt path WrongKind

-- | @domain@: a word.
domainWord :: Reader Text
domainWord path (Node _ v) = case v of
    Scalar (YStr t) -> pure t
    _ -> problemAt path WrongKind

-- | @latent@: a bool.
latentWord :: Reader Bool
latentWord path (Node _ v) = case v of
    Scalar (YBool b) -> pure b
    _ -> problemAt path WrongKind

membershipKeys :: [Text]
membershipKeys = ["domain", "ge", "gt", "le", "lt", "mod", "rem", "latent"]

membershipFields :: Fields -> Checked Membership
membershipFields fs =
    Membership
        <$> required "domain" domainWord fs
        <*> optional "ge" number fs
        <*> optional "gt" number fs
        <*> optional "le" number fs
        <*> optional "lt" number fs
        <*> optional "mod" number fs
        <*> optional "rem" number fs
        <*> optional "latent" latentWord fs

membership :: Reader Membership
membership = record membershipKeys membershipFields

definition :: Reader Definition
definition path node = case nodeValue node of
    Mapping _ ->
        record
            ("be" : membershipKeys)
            (\fs -> Definition <$> required "be" expression fs <*> (Just <$> membershipFields fs))
            path
            node
    _ -> (`Definition` Nothing) <$> expression path node

contract :: Reader Contract
contract = record ["params", "for_some", "let", "rules", "accepts", "yields"] $ \fs ->
    let shapes = named (items expression)
        noShapes = all (maybe True (isEmptyMap . snd) . (`field` fs)) ["accepts", "yields"]
        atLeastOneShape
            | noShapes = problemAt (fieldsPath fs ./ "accepts") MissingKey
            | otherwise = pure ()
     in atLeastOneShape
            *> ( Contract
                    <$> optional "params" (named membership) fs
                    <*> required "for_some" (named membership) fs
                    <*> orNone "let" (named definition) fs
                    <*> orNone "rules" (named expression) fs
                    <*> orNone "accepts" shapes fs
                    <*> orNone "yields" shapes fs
               )
  where
    isEmptyMap n = case nodeValue n of
        Mapping [] -> True
        _ -> False

bound :: Reader Bound
bound = record ["shapes", "variables"] $ \fs ->
    Bound <$> orNone "shapes" (items name) fs <*> orNone "variables" (items name) fs

case' :: Reader Case
case' = record ["instance", "shapes", "variables"] $ \fs ->
    Case
        <$> optional "instance" name fs
        <*> orNone "shapes" (named (items number)) fs
        <*> orNone "variables" (named number) fs

mode :: Reader Mode
mode = record ["bound", "cases"] $ \fs ->
    Mode <$> required "bound" bound fs <*> orNone "cases" (named case') fs

problem :: Reader Problem
problem = record ["contract", "instances", "modes"] $ \fs ->
    Problem
        <$> required "contract" contract fs
        <*> optional "instances" (named (named number)) fs
        <*> orNone "modes" (named mode) fs
