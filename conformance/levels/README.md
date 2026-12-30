# The levels

A group for each level, [`l0/`](l0/) to [`l5/`](l5/), each opening with the spec's example of what the
level adds ([`levels.md`](../../spec/levels.md)), and here, beside them, what no level solves.

## What no level solves

These aren't missing features. Each throws information away, so many different values of the unknowns fit the
same shapes, and no solver could pick one.

> [!CAUTION]
> **No level**
> - **Fewer independent dims than unknowns.** Count the dims that say something new. A dim that repeats another, or
>   is a multiple of it, doesn't count.
> - **A product of unknowns with nothing else.** 12 is 1·12, 2·6, 3·4, 4·3, 6·2 and 12·1.
> - **An unknown that only appears in a yielded shape.** Yields are computed, not solved from.
> - **A rounding step with nothing to undo it.** A quotient alone, a `$floor` or `$ceil` alone, or the convolution
>   formula read backward: several inputs round to the same output.
> - **Polynomials:** an unknown under a power and outside it too, as in `h² + h`. General polynomial solving is out
>   of scope, and a level would only evaluate them.

> [!TIP]
> **What to do instead**
> - Read the unknown directly from some other dim, so the hard expression becomes a check.
> - Turn the formula around: accept the input size, and yield the computed one.
> - If you never need the unknowns' values, mark them `witness: internal`. With the `latent` extension, the solver
>   then only checks that some values exist: “12 is a product of two positive integers”.

At L0 these say “beyond profile, needs L1”: L0 doesn't count equations against unknowns. From L1 up they are
undetermined, with the free unknowns named.

One number, two unknowns, at every level.

[](unpinned_product/ "embed")

h is only computed, never observed.

[](yield_only/ "embed")

A polynomial in h. The answer names monomial, the nearest extension, for information only: monomial never mixes products with $add, so no extension takes it.

[](polynomial/ "embed")

The fix for a product: the call only checks tokens ≥ 1.

[](../extensions/latent/hidden_product/ "embed")

## What the other cases pin

What a level cuts: every operator and relation above L0, over values bound, evaluated forward and solved at L0 as at
L5 (`forward_evaluation`); a term above the level over unknowns left unbound, beyond profile at L1 before the
under-determined part, and `undetermined` at L4 (`max_of_unknowns`).
