# Extensions

<div class="split">
<div>

An extension adds one solving technique to a level, for a kind of contract the ladder doesn't cover.

::: tip In the reference
- **`latent`, hidden factors** (from L2). Internal unknowns are never solved one by one. The solver only checks, at
  compile time, that values exist for the sizes allowed. A product of positive integers can be any positive
  integer. A sum `3h + 5w` with h, w ≥ 1 can be any integer from 8 up except 9, 10, 12 and 15.
:::

::: warning Planned
- **`propagate`, bounds** (from L1). It carries ranges and strides through the contract. It can then tell that
  `[$max, h, 1]` is just `h` when `h ≥ 1`, or that a `$floor` of an integer is the integer itself.
- **`monomial`, products of unknowns** (from L2; it may never be committed). It solves systems of pure products and
  quotients, such as `h·w` together with `h/w`, by factoring the observed numbers into primes. It is never mixed
  with `$add`.
- **`symbolic`, symbolic shapes** (from L2; open). Observed shapes that are themselves expressions, matched by
  algebra rather than numbers.
:::

</div>
<div>

<Snippet case="extensions/latent/bounded_below" at="L2-latent">The call checks the gaps: 16 is 3·2 + 5·2, and 12 is no such sum.</Snippet>

<Snippet case="extensions/latent/hidden_product" at="L2-latent">Without latent, the internal factors are beyond profile: the case needs L2 + latent.</Snippet>

<Snippet case="levels/l4/case_left_open" at="L4">With bounds, h ≥ 1 makes this just h.</Snippet>

<Snippet case="levels/l5/product_and_ratio" at="L5">h² = a[0] · a[1], then w = a[0] / h.</Snippet>

</div>
</div>

## Try it

Edit the case, pick a level, or turn `latent` off, and the solver runs as you type.

<ContractDemo case="extensions/latent/bounded_below" at="L2-latent" />
