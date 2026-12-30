# Extensions

An extension adds one solving technique to a level, for a kind of contract the ladder doesn't cover.

> [!TIP]
> **In the reference**
> - **`latent`, hidden factors** (from L2). Internal unknowns are never solved one by one. The solver only checks, at
>   compile time, that values exist for the sizes allowed. A product of positive integers can be any positive
>   integer. A sum `3h + 5w` with h, w ≥ 1 can be any integer from 8 up except 9, 10, 12 and 15.

> [!WARNING]
> **Planned**
> - **`propagate`, bounds** (from L1). It carries ranges and strides through the contract. It can then tell that
>   `[$max, h, 1]` is just `h` when `h ≥ 1`, or that a `$floor` of an integer is the integer itself.
> - **`monomial`, products of unknowns** (from L2; it may never be committed). It solves systems of pure products and
>   quotients, such as `h·w` together with `h/w`, by factoring the observed numbers into primes. It is never mixed
>   with `$add`.
> - **`symbolic`, symbolic shapes** (from L2; open). Observed shapes that are themselves expressions, matched by
>   algebra rather than numbers.

The call checks the gaps: 16 is 3·2 + 5·2, and 12 is no such sum.

[](latent/bounded_below/ "embed")

Without latent, the internal factors are beyond profile: the case needs L2 + latent.

[](latent/hidden_product/ "embed")

With bounds, h ≥ 1 makes this just h.

[](../levels/l4/case_left_open/ "embed")

h² = a[0] · a[1], then w = a[0] / h.

[](../levels/l5/product_and_ratio/ "embed")

## What the other cases pin

What each extension adds to a level ([`levels.md`](../../spec/levels.md)): [latent](latent/).
