# L5: roots and logs

Undo a power exactly: h² = 9 gives h = 3 by an integer root, and 2ⁿ = 8 gives n = 3 by a discrete log. A value with
no exact root or log, like 7 = h², is rejected.

> [!TIP]
> **Solves**
> - An unknown base with a known exponent. For an even exponent, the membership must give its sign, as `ge: 1`
>   does: 9 has the roots 3 and −3.
> - An unknown exponent with a known base that is positive and not 1.

> [!WARNING]
> **Not at this level**
> - An even power of an unknown whose sign is not given.

> [!NOTE]
> **Cost**
> Cheap at shape sizes: an integer root, or repeated division by the base.

The positive root, since h ≥ 1. 7 has no integer root.

[](exact_root/ "embed")

h := log₂ a[0], exactly.

[](exact_log/ "embed")

h could be 3 or −3, so a[0] never defines h. The answer names monomial, for information only: declare the sign instead.

[](unsigned_square/ "embed")

## What the other cases pin

Roots, with the sign from a variable's or a sym's membership (`roots`); a square whose base has no known sign, beyond L5 (`unsigned_square`); logs (`logs`); exponents and bases read at the call (`call_time_powers`) and fixed by parameters (`parameter_powers`); powers as a block's coefficients (`power_coefficients`).
