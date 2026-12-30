{- |
Module      : Caliper
Description : The reference implementation of caliper-contracts: the module map

@caliper-contracts@ solves the dimension expressions of shape contracts. Given a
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

* "Caliper.Algebra": exact polynomials, rational functions, and the linear
  algebra of L2's blocks (@spec/levels.md@, L2).
* "Caliper.Compare": comparing two results by structure (@spec/format.md@,
  Comparing results).
* "Caliper.Conformance": running the conformance corpus: checking each case
  by kind of difference, and blessing it (@conformance/README.md@).
* "Caliper.Diagnostic": problem codes, the stage that reports each, and the
  order results list them in (@spec/format.md@, Reading a case).
* "Caliper.Eval": the operators' meaning over exact rationals, and forward
  evaluation (@spec/levels.md@).
* "Caliper.Expr": surface expressions, their operators and relations, and
  reading them from YAML (@spec/format.md@, Expressions).
* "Caliper.Factored": blocks whose coefficients read only constants and
  parameters, factored once at instantiate and solved at each call by
  substitution: the factored strategy's own (@spec/stages.md@, rule 5).
* "Caliper.Instantiate": the instantiate stage at L0 to L4: the parameter domain,
  and the schedule an instance runs (@spec/stages.md@, instantiate).
* "Caliper.Membership": memberships, a class and a range in it, and the rules
  of their form (@spec/format.md@, Membership).
* "Caliper.Number": exact rational values, their number atoms, and floored
  division (@spec/format.md@, Numbers).
* "Caliper.Operand": the memberships operators put on their operands, and
  the guarded requirements they give in an expression (@spec/format.md@,
  Operand memberships).
* "Caliper.Out": the YAML values results and a case's files are written as,
  expressions among them (@spec/format.md@, Writing YAML).
* "Caliper.Path": paths into a conformance case, its expressions, and its
  parameter values (@spec/format.md@, Paths).
* "Caliper.Plan": the determine stage at L0 to L4: the profile a contract needs,
  and which equations bind each variable (@spec/stages.md@, determine).
* "Caliper.Profile": language levels, extensions, and profiles
  (@spec/levels.md@).
* "Caliper.Resolve": the resolve stage's checks, and the 'Resolved' case
  they give (@spec/format.md@, Resolving a case).
* "Caliper.Result": a case solved at L0 to L4, and its result written as YAML
  (@spec/format.md@, Results).
* "Caliper.Run": the invoke stage at L0 to L4: running a concrete schedule on an
  invocation's values, and the failures a rejection reports (@spec/stages.md@,
  invoke); or, as @fast-reject@ runs it, a rejection with no report.
* "Caliper.Semigroup": the gaps of a numerical semigroup, which a sealed
  affine node whose lower bounds bind excludes (@spec/levels.md@, @latent@).
* "Caliper.Signature": binding times, implied rules and call requirements,
  and the parameter domain a template publishes (@spec/stages.md@, resolve).
* "Caliper.Stages": read's tree and resolve's system,
  printed and loaded, and the reference determination's cases
  (@spec/format.md@, Checking the corpus).
* "Caliper.Strategy": the caller's operations, compile, instantiate and
  invoke, over 'ProcessTemplate' and 'ProcessInstance'; the strategies, the
  target config, and each strategy's sections (@spec/stages.md@, The caller's
  operations); and a rejection with no report, run again through the
  reference strategy to give the reference's report.
* "Caliper.Syntax": the read stage: a conformance case, read into its parts,
  or its problems (@spec/stages.md@, read).
* "Caliper.System": purification: a resolved contract as nodes, definitions,
  equations and checks, and evaluating them (@spec/stages.md@, resolve).
* "Caliper.Template": the complete template, and what the cover rule prunes
  from it (@spec/stages.md@, The complete template, and prune).

"Caliper.Corpus" is the corpus's layout: a folder per case, its form, and
the case document and results assembled from its files (@spec/format.md@, The
corpus); "Caliper.Corpus.Index", "Caliper.Corpus.Select" and
"Caliper.Corpus.Splice" are its indexes, its selectors, and the rewriting
of one block of a file. Their names are the corpus's, so they are not
re-exported here.

"Caliper.Yaml" reads a YAML document, by the core schema, into a located tree
(@spec/format.md@, Reading YAML). Its names, such as 'Caliper.Yaml.Node', are
generic, so it is not re-exported here: import it qualified.
-}
module Caliper (
    module Caliper.Compare,
    module Caliper.Conformance,
    module Caliper.Diagnostic,
    module Caliper.Eval,
    module Caliper.Expr,
    module Caliper.Factored,
    module Caliper.Instantiate,
    module Caliper.Membership,
    module Caliper.Number,
    module Caliper.Operand,
    module Caliper.Out,
    module Caliper.Path,
    module Caliper.Plan,
    module Caliper.Profile,
    module Caliper.Resolve,
    module Caliper.Result,
    module Caliper.Run,
    module Caliper.Semigroup,
    module Caliper.Signature,
    module Caliper.Stages,
    module Caliper.Strategy,
    module Caliper.Syntax,
    module Caliper.System,
    module Caliper.Template,
) where

import Caliper.Compare
import Caliper.Conformance
import Caliper.Diagnostic
import Caliper.Eval
import Caliper.Expr
import Caliper.Factored
import Caliper.Instantiate
import Caliper.Membership
import Caliper.Number
import Caliper.Operand
import Caliper.Out
import Caliper.Path
import Caliper.Plan
import Caliper.Profile
import Caliper.Resolve
import Caliper.Result
import Caliper.Run
import Caliper.Semigroup
import Caliper.Signature
import Caliper.Stages
import Caliper.Strategy
import Caliper.Syntax
import Caliper.System
import Caliper.Template
