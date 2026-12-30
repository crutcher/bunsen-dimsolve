* [abs](abs/) - L4 splits an abs into two cases
* [backward](backward/) - The guide's convolution, solved backward
* [check_max](check_max/) - Unknowns read directly make a piecewise term a check, at L0
* [div_check](div_check/) - A dividend read directly makes its division a check, at L0
* [div_mod](div_mod/) - A division with both halves
* [forward](forward/) - The guide's convolution, solved forward
* [hidden_product](hidden_product/) - The fix for a product whose factors are never read back
* [hidden_sum](hidden_sum/) - A sealed sum 3h + 5w, with h, w >= 1
* [known_first](known_first/) - A product of unknowns, once one is known
* [log](log/) - L5 undoes a power of 2 by an exact log
* [max_drops](max_drops/) - A piece that drops an unknown
* [max_one](max_one/) - With h >= 1, [$max, h, 1] is h, which bounds would show
* [monomial](monomial/) - Products and quotients of unknowns
* [no_sign](no_sign/) - A square of an unknown whose sign isn't given
* [polynomial](polynomial/) - A polynomial in h
* [product](product/) - A product of unknowns with nothing else
* [quotient](quotient/) - A quotient alone loses the remainder
* [repeat](repeat/) - A dim that repeats another adds no rank
* [square](square/) - L5 undoes a square by an exact root, the positive one since h >= 1
* [sum_diff](sum_diff/) - Two unknowns tangled in both dims
* [tile](tile/) - L1 undoes one equation
* [twice](twice/) - An unknown that occurs twice in a dim
* [two_abs](two_abs/) - Two splits give four cases, and each runs at the call
* [undecided](undecided/) - Two solutions, and a case each level can't decide
* [yield_only](yield_only/) - An unknown that only a yield reads is never solved for
