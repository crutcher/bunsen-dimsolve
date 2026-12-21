{- |
Module      : DimSolve.Diagnostic
Description : The problems that make a problem document invalid, and their order

When a problem document breaks a rule of @spec/format.md@, its result is
@invalid@, and lists its __problems__: each a 'Code' at a 'Path'. The read and
resolve stages report them; this module holds what they have in common.

Problems are compared by structure, never by message (@AGENTS.md@), so a
'Diagnostic' has no message.

>>> codeName MissingKey
"missing_key"
>>> let modes = Diagnostic (inDocument (docRoot ./ "modes")) WrongKind
>>> map renderDiagnostic (sortDiagnostics [modes, Diagnostic (inDocument docRoot) Yaml])
["(root): yaml","modes: wrong_kind"]
-}
module DimSolve.Diagnostic (
    -- * Codes
    Code (..),
    codeName,
    Stage (..),
    codeStage,

    -- * Problems
    Diagnostic (..),
    sortDiagnostics,
    renderDiagnostic,
) where

import Data.List (nubBy, sortOn)
import Data.Text (Text)
import DimSolve.Path

-- $setup
-- >>> import DimSolve.Path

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
    | -- | Malformed S-expression text, or a name position that does not hold a name.
      Syntax
    | -- | A number position holds something else.
      NotANumber
    | -- | A name that may not be used.
      ReservedName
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
    | -- | A mode's @bound@ names a parameter.
      ParameterInMode
    | -- | Given values that don't match what they give.
      GivenMismatch
    | -- | A division by zero among constants alone.
      DivisionByZero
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
    UnknownName -> "unknown_name"
    DuplicateName -> "duplicate_name"
    Arity -> "arity"
    RelationPosition -> "relation_position"
    LetOrder -> "let_order"
    MembershipForm -> "membership_form"
    ParameterInMode -> "parameter_in_mode"
    GivenMismatch -> "given_mismatch"
    DivisionByZero -> "division_by_zero"

-- | The stages that report problems (@spec/stages.md@).
data Stage
    = -- | Reading the YAML, the expressions, and the document's form.
      Read
    | -- | Resolving names, and the system's rules.
      Resolve
    deriving stock (Eq, Ord, Show, Enum, Bounded)

{- | The stage that reports a code (@spec/format.md@, Reading a problem).

>>> [c | c <- [minBound ..], codeStage c == Read]
[Yaml,WrongKind,UnknownKey,MissingKey,Syntax,NotANumber,ReservedName,Arity]
-}
codeStage :: Code -> Stage
codeStage = \case
    Yaml -> Read
    WrongKind -> Read
    UnknownKey -> Read
    MissingKey -> Read
    Syntax -> Read
    NotANumber -> Read
    ReservedName -> Read
    Arity -> Read
    UnknownName -> Resolve
    DuplicateName -> Resolve
    RelationPosition -> Resolve
    LetOrder -> Resolve
    MembershipForm -> Resolve
    ParameterInMode -> Resolve
    GivenMismatch -> Resolve
    DivisionByZero -> Resolve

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
["contract.accepts.a[10]: syntax","contract.accepts.a[2]: arity"]
-}
sortDiagnostics :: [Diagnostic] -> [Diagnostic]
sortDiagnostics = nubBy (\a b -> key a == key b) . sortOn key
  where
    key (Diagnostic at code) = (renderPath at, codeName code)

-- | A problem as one line of text, for people.
renderDiagnostic :: Diagnostic -> Text
renderDiagnostic (Diagnostic at code) = renderPath at <> ": " <> codeName code
