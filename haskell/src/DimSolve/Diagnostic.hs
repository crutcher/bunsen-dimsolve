{- |
Module      : DimSolve.Diagnostic
Description : The problems that make a conformance case invalid, and their order

When a conformance case breaks a rule of @spec/format.md@, its result is
@invalid@, and lists its __problems__: each a 'Code' at a 'Path'. The read and
resolve stages report them; this module holds what they have in common.

Problems are compared by structure, never by message (@AGENTS.md@), so a
'Diagnostic' has no message.

>>> codeName MissingKey
"missing_key"
>>> let invocations = Diagnostic (inDocument (docRoot ./ "invocations")) WrongKind
>>> map renderDiagnostic (sortDiagnostics [invocations, Diagnostic (inDocument docRoot) Yaml])
["$case: yaml","$case.invocations: wrong_kind"]
-}
module DimSolve.Diagnostic (
    -- * Codes
    Code (..),
    codeName,
    Stage (..),
    codeStages,

    -- * Problems
    Diagnostic (..),
    sortDiagnostics,
    renderDiagnostic,

    -- * Gathering problems
    Checked,
    failWith,
    report,
    andThen,
    runChecked,
) where

import Data.List (nubBy, sortOn)
import Data.Text (Text)
import DimSolve.Path

{- $setup
>>> import DimSolve.Path
-}

-- | The problem codes of @spec/format.md@.
data Code
    = -- | The document can't be read as YAML.
      Yaml
    | -- | A YAML node of the wrong kind: a list, a map or a scalar where another is needed.
      WrongKind
    | -- | A key that the format doesn't describe.
      UnknownKey
    | -- | A required key is absent.
      MissingKey
    | {- | In an expression, a string that is neither a number atom nor a name, a
      float, or a list that is empty or headed by no operator or relation; or a
      name position that does not hold a name.
      -}
      Syntax
    | -- | A number position holds something else.
      NotANumber
    | -- | A name that may not be used.
      ReservedName
    | {- | A contract's @label@ longer than 80 characters or with a line break,
      or a @label@ or @description@ with a control character other than, in a
      @description@, the line feed.
      -}
      TextForm
    | -- | A name that is never defined.
      UnknownName
    | -- | A name defined more than once in its namespace.
      DuplicateName
    | -- | An operator with the wrong number of arguments.
      Arity
    | -- | A relation where a value is needed, or a value where a relation is needed.
      RelationPosition
    | -- | A @let@ expression that uses a later sym, or itself.
      LetOrder
    | -- | A membership that breaks its own rules.
      MembershipForm
    | -- | Given values that don't match what they give.
      GivenMismatch
    | -- | A constant operand outside the membership its operator puts on it, where its guards hold.
      OperandDomain
    | -- | A written rule or a declared requirement over constants alone that doesn't hold.
      NeverHolds
    | -- | A number past the bound: written in a case, or a constant's value.
      Bound
    deriving stock (Eq, Ord, Show, Enum, Bounded)

-- | A code as results write it.
codeName :: Code -> Text
codeName = \case
    Yaml -> "yaml"
    WrongKind -> "wrong_kind"
    UnknownKey -> "unknown_key"
    MissingKey -> "missing_key"
    Syntax -> "syntax"
    NotANumber -> "not_a_number"
    ReservedName -> "reserved_name"
    TextForm -> "text_form"
    UnknownName -> "unknown_name"
    DuplicateName -> "duplicate_name"
    Arity -> "arity"
    RelationPosition -> "relation_position"
    LetOrder -> "let_order"
    MembershipForm -> "membership_form"
    GivenMismatch -> "given_mismatch"
    OperandDomain -> "operand_domain"
    NeverHolds -> "never_holds"
    Bound -> "bound"

-- | The stages that report problems (@spec/stages.md@).
data Stage
    = -- | Reading the YAML, the expressions, and the document's form.
      Read
    | -- | Resolving names, and the system's rules.
      Resolve
    deriving stock (Eq, Ord, Show, Enum, Bounded)

{- | The stages that report a code (@spec/format.md@, Reading a case): one,
but for @bound@, which read reports for a written number, and resolve for a
constant's value.

>>> [c | c <- [minBound ..], Read `elem` codeStages c]
[Yaml,WrongKind,UnknownKey,MissingKey,Syntax,NotANumber,ReservedName,TextForm,Arity,Bound]
>>> codeStages Bound
[Read,Resolve]
-}
codeStages :: Code -> [Stage]
codeStages = \case
    Yaml -> [Read]
    WrongKind -> [Read]
    UnknownKey -> [Read]
    MissingKey -> [Read]
    Syntax -> [Read]
    NotANumber -> [Read]
    ReservedName -> [Read]
    TextForm -> [Read]
    Arity -> [Read]
    UnknownName -> [Resolve]
    DuplicateName -> [Resolve]
    RelationPosition -> [Resolve]
    LetOrder -> [Resolve]
    MembershipForm -> [Resolve]
    GivenMismatch -> [Resolve]
    OperandDomain -> [Resolve]
    NeverHolds -> [Resolve]
    Bound -> [Read, Resolve]

-- | One problem: a code, at a path.
data Diagnostic = Diagnostic
    { diagnosticAt :: Path
    -- ^ Where the problem is.
    , diagnosticCode :: Code
    -- ^ What it is.
    }
    deriving stock (Eq, Show)

{- | Puts problems in the order results list them: by their path as text,
compared by code point, then by their code's name; and reports each once.

>>> let at p = inDocument (docRoot ./ "contract" ./ "accepts" ./ "a" .! p)
>>> let found = [Diagnostic (at 10) Syntax, Diagnostic (at 2) Arity, Diagnostic (at 10) Syntax]
>>> map renderDiagnostic (sortDiagnostics found)
["accepts.a[10]: syntax","accepts.a[2]: arity"]
-}
sortDiagnostics :: [Diagnostic] -> [Diagnostic]
sortDiagnostics = nubBy (\a b -> key a == key b) . sortOn key
  where
    key (Diagnostic at code) = (renderPath at, codeName code)

-- | A problem as one line of text, for people.
renderDiagnostic :: Diagnostic -> Text
renderDiagnostic (Diagnostic at code) = renderPath at <> ": " <> codeName code

{- | A result, or the problems that keep it from being given. Its 'Applicative'
gathers the problems of every part, so that a stage reports all it finds; a
step that needs an earlier step's result uses 'andThen', which stops there.

>>> let at k = Diagnostic (inDocument (docRoot ./ k))
>>> let both = (,) <$> failWith [at "b" Arity] <*> failWith [at "a" Syntax] :: Checked ((), ())
>>> either (map renderDiagnostic) (const []) (runChecked both)
["$case.a: syntax","$case.b: arity"]
>>> runChecked (report [] *> pure 'x')
Right 'x'
-}
newtype Checked a = Checked (Either [Diagnostic] a)

instance Functor Checked where
    fmap f (Checked r) = Checked (fmap f r)

instance Applicative Checked where
    pure = Checked . Right
    Checked (Left a) <*> Checked (Left b) = Checked (Left (a <> b))
    Checked (Left a) <*> Checked (Right _) = Checked (Left a)
    Checked (Right _) <*> Checked (Left b) = Checked (Left b)
    Checked (Right f) <*> Checked (Right x) = Checked (Right (f x))

-- | No result: these problems.
failWith :: [Diagnostic] -> Checked a
failWith = Checked . Left

-- | These problems, if there are any.
report :: [Diagnostic] -> Checked ()
report = \case
    [] -> pure ()
    ds -> failWith ds

-- | A step that needs an earlier step's result. It stops at the earlier step's problems.
andThen :: Checked a -> (a -> Checked b) -> Checked b
andThen (Checked r) k = either failWith k r

-- | The result, or the problems in the order results list them ('sortDiagnostics').
runChecked :: Checked a -> Either [Diagnostic] a
runChecked (Checked r) = either (Left . sortDiagnostics) Right r
