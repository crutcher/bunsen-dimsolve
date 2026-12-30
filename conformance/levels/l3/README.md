# L3: division with remainder

Integer division splits a number into a quotient and a remainder: h = 32·q + r, with 0 ≤ r < 32. The solver
treats q and r as two more unknowns, solves for them, then rebuilds h.

> [!TIP]
> **Solves**
> - The divisor is known: a constant or a parameter.
> - The solver gets **both** halves: the quotient and the remainder each appear somewhere, or the dividend itself is
>   read elsewhere, which turns the division into a check.

> [!WARNING]
> **Not at this level**
> - A quotient alone, or a `$floor` or `$ceil` alone. 32 different values of h share each quotient, so the remainder
>   is lost. The solver reports that it needs `propagate`, since bounds could sometimes pin the value. Here they
>   can't, so treat it as [no level](../).
> - A divisor that is itself unknown: `[$div, h, w]` is never opened.

> [!NOTE]
> **Cost**
> Each division adds two unknowns and one equation, plus a range check on the remainder at each call.

Quotient 3 and remainder 5 rebuild h = 101. A remainder of 40 is out of range.

[](div_mod/ "embed")

h is read directly, so the division is only a check.

[](div_check/ "embed")

A quotient alone loses the remainder.

[](lost_remainder/ "embed")

The convolution formula read backward: s different input sizes give each output size.

[](conv_backward/ "embed")

## What the other cases pin

A division of a solved variable, computed forward (`known_dividend`); a variable rebuilt from its quotient and remainder (`quotient_and_remainder`); a quotient that must be an integer and a remainder below its divisor, and a ceiling's division (`division_ranges`); two divisions of one variable, the second a check (`two_divisions`); a variable and its quotient solved as a block (`quotient_block`); a quotient alone, which leaves a family of values, beyond L3 (`quotient_alone`); coefficients that are rational functions of the parameters, beyond L3 (`rational_coefficients`).
