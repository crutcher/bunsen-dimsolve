# Which contracts solve

Each accepted dim is an equation: its expression equals the size you observed. The solver's job is to find every
unknown from those equations. Each level, L0 to L5, can untangle one more kind of equation, and every level can
still *evaluate* every operator once the unknowns under it are known.

So the question for an author is never “which operators did I use?” It is **“where does each unknown sit, the
first time the solver can get at it?”**

Each level does everything the levels below it do. Levels, and the solver's strategies, may say no at different
stages, but whenever two of them accept a call, they give the same witness: a solve accepts only with the input's
one solution. A contract that needs more than a solver's level is **beyond profile**: the solver says which level
it needs, and doesn't reject the input.

## Reading a contract the way the solver does

<div class="split">
<div>

- **Unknowns** are the `for_some` variables. **Parameters** are known once per instance, before any call.
  **Observed dims** are known at each call.
- **Solving runs one way:** from the accepted shapes to the unknowns. The yielded shapes are then only computed,
  never solved from. A formula that is hard to invert is often free when it's turned around, as the convolution
  here shows.
- **Order matters.** Once an unknown is known, every later appearance of it is just a value. `h · w` is a product
  of two unknowns, which nothing solves. Once `h` is read elsewhere, it is `w` times a number, which L1 solves.
- **There are four answers.**
  - *Solvable*: the solver finds every unknown.
  - *Beyond profile*: a higher level, or an extension, would be needed.
  - *Undetermined*: no solver could, because the shapes don't hold enough information.
  - *Rejected*: at a call, the observed sizes don't fit the contract.

Every example on these pages is a case in the conformance corpus, a folder under `conformance/`. It shows the
case's contract, and under it each of the case's tests: the shapes it gives, and the outcome it expects. The verdict
is that case's expected result, which every implementation is tested against. The case's name, beside the verdict,
links to its own page in [the corpus](/reference/corpus/), with every test at each profile the case is pinned at.

<p class="legend"><span class="ok">solvable at this level</span><span class="up">needs a higher level or an extension</span><span class="no">undetermined: no level solves it</span></p>

</div>
<div>

<Snippet case="levels/l0/conv_forward" at="L0">Forward: n is read, and y is computed.</Snippet>

<Snippet case="levels/l3/conv_backward" at="L3">Backward: the same formula, solved for n. With s = 2, two input sizes give each output size.</Snippet>

<Snippet case="levels/l1/known_factor" at="L1">A product of unknowns, once h is known from a[1]: w := a[0] / h.</Snippet>

</div>
</div>

## A quick test: take the first question that's yes

Ask these for each unknown, in order, at the first place the solver can reach it. The contract needs the highest
level any of its unknowns needs. If none is yes for some unknown, read [What no level solves](/reference/corpus/levels).

| | Question | Level |
|----|----|----|
| 1 | Does it stand alone in some dim? | [L0](/reference/corpus/levels/l0) |
| 2 | Does it appear once in some dim, where all else is known? | [L1](/reference/corpus/levels/l1) |
| 3 | Is it tangled with other unknowns, but only linearly? | [L2](/reference/corpus/levels/l2) |
| 4 | Is it under `$div`, `$mod`, `$floor` or `$ceil` by a known divisor? | [L3](/reference/corpus/levels/l3) |
| 5 | Is it under `$min`, `$max`, `$abs` or `$if`? | [L4](/reference/corpus/levels/l4) |
| 6 | Is it under `$pow`? | [L5](/reference/corpus/levels/l5) |
