# L0: read and check

Read each unknown directly from a dim where it stands alone, or from an equality rule whose other side is already
known. Then compute everything else and check it against what was observed. Nothing is ever solved for.

> [!TIP]
> **Solves**
> - An unknown that is a whole dim by itself: `x: [b, n]`.
> - An `$eq` rule, `[$eq, w, …]`, whose right side is already known.
> - Any expression at all, once its unknowns are known: products, divisions, `$max`, powers. Each becomes a check
>   or a computed yield.

> [!WARNING]
> **Not at this level**
> - An unknown that only ever appears inside a larger expression: L1 or above.

> [!NOTE]
> **Cost**
> One pass over the dims. Each check is one evaluation.

h and w are read directly; a[2] is just checked against max(h, w).

[](max_check/ "embed")

A convolution's output size, computed forward from n.

[](conv_forward/ "embed")

w only appears inside h · w, so L0 can't read it: the case needs L1.

[](../l1/known_factor/ "embed")

## What the other cases pin

A membership with values left out (`excluded_values`); operator words as names (`operator_words`); a dim that is checked, and fails as `equality` with its value (`dim_check`); rules that bind in rounds, and the checks left over (`rounds`); the failures a rejection reports, and those it leaves out (`reported_failures`); a constant divisor, which needs no check (`constant_operand`); a value past the bound at the call (`term_past_bound`), and the partial results of a long sum or product (`partial_results`).
