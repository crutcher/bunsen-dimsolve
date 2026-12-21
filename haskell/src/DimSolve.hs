{- |
Module      : DimSolve
Description : The reference implementation of dimsolve: the module map

@dimsolve@ solves the dimension expressions of shape contracts. Given a
contract's variables, definitions, rules and per-dimension expressions, and the
values a use binds, it gives the witness and the evaluated shapes, or a
rejection that names the constraint that failed.

This package is the reference implementation of the specification in the
repository's @spec/@ directory. It transcribes the specification as plainly as it
can, and favours obvious correctness over speed. Where it and the specification
disagree, one of them is wrong, and the fix starts in the specification.

= Modules

Processing follows the stages of @spec/stages.md@. Each stage has a module of its
own, and its own types:

* "DimSolve.Number": exact rational values, their number atoms, and floored
  division (@spec/format.md@, Numbers).
* "DimSolve.Profile": language levels, extensions, and profiles
  (@spec/levels.md@).
-}
module DimSolve (
    module DimSolve.Number,
    module DimSolve.Profile,
) where

import DimSolve.Number
import DimSolve.Profile
