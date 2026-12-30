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

* "DimSolve.Algebra": exact polynomials, rational functions, and the linear
  algebra of L2's blocks (@spec/levels.md@, L2).
* "DimSolve.Compare": comparing two results by structure (@spec/format.md@,
  Comparing results).
* "DimSolve.Conformance": running the conformance corpus: checking each case
  by kind of difference, and blessing it (@conformance/README.md@).
* "DimSolve.Diagnostic": problem codes, the stage that reports each, and the
  order results list them in (@spec/format.md@, Reading a case).
* "DimSolve.Eval": the operators' meaning over exact rationals, and forward
  evaluation (@spec/levels.md@).
* "DimSolve.Expr": surface expressions, their operators and relations, and
  reading them from YAML (@spec/format.md@, Expressions).
* "DimSolve.Factored": blocks whose coefficients read only constants and
  parameters, factored once at instantiate and solved at each call by
  substitution: the factored strategy's own (@spec/stages.md@, rule 5).
* "DimSolve.Instantiate": the instantiate stage at L0 to L4: the parameter domain,
  and the schedule an instance runs (@spec/stages.md@, instantiate).
* "DimSolve.Membership": memberships, a class and a range in it, and the rules
  of their form (@spec/format.md@, Membership).
* "DimSolve.Number": exact rational values, their number atoms, and floored
  division (@spec/format.md@, Numbers).
* "DimSolve.Operand": the memberships operators put on their operands, and
  the guarded requirements they give in an expression (@spec/format.md@,
  Operand memberships).
* "DimSolve.Out": the YAML values results and a case's files are written as,
  expressions among them (@spec/format.md@, Writing YAML).
* "DimSolve.Path": paths into a conformance case, its expressions, and its
  parameter values (@spec/format.md@, Paths).
* "DimSolve.Plan": the determine stage at L0 to L4: the profile a contract needs,
  and which equations bind each variable (@spec/stages.md@, determine).
* "DimSolve.Profile": language levels, extensions, and profiles
  (@spec/levels.md@).
* "DimSolve.Resolve": the resolve stage's checks, and the 'Resolved' case
  they give (@spec/format.md@, Resolving a case).
* "DimSolve.Result": a case solved at L0 to L4, and its result written as YAML
  (@spec/format.md@, Results).
* "DimSolve.Run": the invoke stage at L0 to L4: running a concrete schedule on an
  invocation's values, and the failures a rejection reports (@spec/stages.md@,
  invoke); or, as @fast-reject@ runs it, a rejection with no report.
* "DimSolve.Semigroup": the gaps of a numerical semigroup, which a sealed
  affine node whose lower bounds bind excludes (@spec/levels.md@, @latent@).
* "DimSolve.Signature": binding times, implied rules and call requirements,
  and the parameter domain a template publishes (@spec/stages.md@, resolve).
* "DimSolve.Stages": read's tree and resolve's system,
  printed and loaded, and the reference determination's cases
  (@spec/format.md@, Checking the corpus).
* "DimSolve.Strategy": the caller's operations, compile, instantiate and
  invoke, over 'ProcessTemplate' and 'ProcessInstance'; the strategies, the
  target config, and each strategy's sections (@spec/stages.md@, The caller's
  operations); and a rejection with no report, run again through the
  reference strategy to give the reference's report.
* "DimSolve.Syntax": the read stage: a conformance case, read into its parts,
  or its problems (@spec/stages.md@, read).
* "DimSolve.System": purification: a resolved contract as nodes, definitions,
  equations and checks, and evaluating them (@spec/stages.md@, resolve).
* "DimSolve.Template": the complete template, and what the cover rule prunes
  from it (@spec/stages.md@, The complete template, and prune).

"DimSolve.Corpus" is the corpus's layout: a folder per case, its form, and
the case document and results assembled from its files (@spec/format.md@, The
corpus); "DimSolve.Corpus.Index", "DimSolve.Corpus.Select" and
"DimSolve.Corpus.Splice" are its indexes, its selectors, and the rewriting
of one block of a file. Their names are the corpus's, so they are not
re-exported here.

"DimSolve.Yaml" reads a YAML document, by the core schema, into a located tree
(@spec/format.md@, Reading YAML). Its names, such as 'DimSolve.Yaml.Node', are
generic, so it is not re-exported here: import it qualified.
-}
module DimSolve (
    module DimSolve.Compare,
    module DimSolve.Conformance,
    module DimSolve.Diagnostic,
    module DimSolve.Eval,
    module DimSolve.Expr,
    module DimSolve.Factored,
    module DimSolve.Instantiate,
    module DimSolve.Membership,
    module DimSolve.Number,
    module DimSolve.Operand,
    module DimSolve.Out,
    module DimSolve.Path,
    module DimSolve.Plan,
    module DimSolve.Profile,
    module DimSolve.Resolve,
    module DimSolve.Result,
    module DimSolve.Run,
    module DimSolve.Semigroup,
    module DimSolve.Signature,
    module DimSolve.Stages,
    module DimSolve.Strategy,
    module DimSolve.Syntax,
    module DimSolve.System,
    module DimSolve.Template,
) where

import DimSolve.Compare
import DimSolve.Conformance
import DimSolve.Diagnostic
import DimSolve.Eval
import DimSolve.Expr
import DimSolve.Factored
import DimSolve.Instantiate
import DimSolve.Membership
import DimSolve.Number
import DimSolve.Operand
import DimSolve.Out
import DimSolve.Path
import DimSolve.Plan
import DimSolve.Profile
import DimSolve.Resolve
import DimSolve.Result
import DimSolve.Run
import DimSolve.Semigroup
import DimSolve.Signature
import DimSolve.Stages
import DimSolve.Strategy
import DimSolve.Syntax
import DimSolve.System
import DimSolve.Template
