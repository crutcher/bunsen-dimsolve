# L2: linear systems

Take the dims that tangle several unknowns together, linearly, and solve them all at once by Gaussian elimination,
the method from linear algebra class, in exact fractions.

> [!TIP]
> **Solves**
> - Every unknown is only added, subtracted, or multiplied by a **known** value. `h + h` is just `2h`.
> - At least as many **independent** dims as tangled unknowns. A dim that repeats another adds nothing.
> - Coefficients from parameters: whether the system can be solved is then checked once for each instance.

> [!WARNING]
> **Not at this level**
> - An unknown times an unknown, or an unknown in a divisor alongside other unknowns: that is no longer linear.

> [!NOTE]
> **Cost**
> Elimination on a block of n equations costs about n³ arithmetic steps, on exact fractions. Contracts usually have
> small blocks. A block whose coefficients come from observed sizes can turn out singular at a call.

Two equations, two unknowns. halves gives 9/2 and 3/2, which are not integers.

[](sum_diff/ "embed")

A block of one equation: 2h = a[0].

[](doubled_unknown/ "embed")

The second dim repeats the first: one equation, two unknowns.

[](repeated_dim/ "embed")

## What the other cases pin

Blocks: of one equation (`repeated_unknown`), in later rounds (`chained_blocks`), and in path order (`block_order`). Exact rank (`rank`), and free variables that differ from L1's (`free_by_level`); coefficients that cancel (`cancelled_coefficient`), a term over constants (`constant_term`), and a coefficient of 0, still read (`zero_coefficient_cycle`); a product of unknowns, beyond L2 (`product_of_unknowns`). When a block is singular: never (`constant_determinant`), decided at the instance though written with call-time values (`cancelled_call_term`, `cancelled_call_factor`, `call_time_denominator`, `call_time_rests`). Divisors in coefficients: over a parameter (`parameter_divisor`), in terms that cancel (`cancelled_divisor`), and with no value (`zero_divisor`). A block that reads a failed value (`tainted_block`, `tainted_given_dim`); the bound on a block's values and terms (`block_past_bound`); powers past the exponent limit in coefficients, over parameters (`exponent_limit`) and over a value known at the call (`exponent_limit_call`).
