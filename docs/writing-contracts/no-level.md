# What no level solves

<div class="split">
<div>

These aren't missing features. Each throws information away, so many different values of the unknowns fit the
same shapes, and no solver could pick one.

::: danger No level
- **Fewer independent dims than unknowns.** Count the dims that say something new. A dim that repeats another, or
  is a multiple of it, doesn't count.
- **A product of unknowns with nothing else.** 12 is 1·12, 2·6, 3·4, 4·3, 6·2 and 12·1.
- **An unknown that only appears in a yielded shape.** Yields are computed, not solved from.
- **A rounding step with nothing to undo it.** A quotient alone, a `$floor` or `$ceil` alone, or the convolution
  formula read backward: several inputs round to the same output.
- **Polynomials:** an unknown under a power and outside it too, as in `h² + h`. General polynomial solving is out
  of scope, and a level would only evaluate them.
:::

::: tip What to do instead
- Read the unknown directly from some other dim, so the hard expression becomes a check.
- Turn the formula around: accept the input size, and yield the computed one.
- If you never need the unknowns' values, mark them `witness: internal`. With the `latent` extension, the solver
  then only checks that some values exist: “12 is a product of two positive integers”.
:::

At L0 these say “beyond profile, needs L1”: L0 doesn't count equations against unknowns. From L1 up they are
undetermined, with the free unknowns named.

</div>
<div>

<Snippet case="levels/unpinned_product" at="L1">One number, two unknowns, at every level.</Snippet>

<Snippet case="levels/yield_only" at="L1">h is only computed, never observed.</Snippet>

<Snippet case="levels/polynomial" at="L5">A polynomial in h. The answer names monomial, the nearest extension, for information only: monomial never mixes products with $add, so no extension takes it.</Snippet>

<Snippet case="extensions/latent/hidden_product" at="L2-latent">The fix for a product: the call only checks tokens ≥ 1.</Snippet>

</div>
</div>
