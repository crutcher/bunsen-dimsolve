# L1: one at a time

Solve one equation for one unknown, the way you would by hand: undo the operations from the outside in. Each
unknown found can unlock the next, so the solver works in rounds.

> [!TIP]
> **Solves**
> - The unknown appears **once** in the dim, and everything else in that dim is already known.
> - Between the top of the dim and the unknown there are only `+`, `−`, negation, multiplying by a known value, and
>   dividing by or into a known value.
> - Chains: `h` from one dim, then `w` from `h · w`, then `c` from `c + w`.

> [!WARNING]
> **Not at this level**
> - The same unknown twice in one dim, as in `h + h`: L2.
> - Two unknowns tangled in every dim they share, like `h + w` and `h − w`: L2.

> [!NOTE]
> **Cost**
> Still a straight line of arithmetic per call. Each step that divides by a known value adds a nonzero check: once
> per instance for a parameter, at each call for an observed size.

h is read, then w := a[0] / h.

[](known_factor/ "embed")

h := (a[0] − 2·pad) / tile. tile ≠ 0 is checked once for each instance, and 13/4 is not an integer.

[](tiled_dim/ "embed")

h appears twice in a[0], so L1 can't invert it: the case needs L2.

[](../l2/doubled_unknown/ "embed")

## What the other cases pin

A factor of 0, which never solves for its unknown (`constant_zero_factor`); unknowns that the sizes never determine (`undetermined_sum`, `division_in_yield`); conditions on an instance, one marked pruned, and a refused instance (`determinacy_conditions`); an unknown in a divisor, whose quotient must not be 0, at the call and at the instance (`unknown_divisor`), a quotient that must be 0 (`constant_zero_quotient`), and one over a numerator known at the call (`vacuous_numerator`); an unsolvable instance before a refused one (`conditions_and_vacuity`); an internal variable (`internal_variable`); a divisor checked though its dividend has no value (`divisor_without_dividend`); a solved value past the bound (`inverse_past_bound`), and partial results on the way to an unknown (`partial_inversion`).
