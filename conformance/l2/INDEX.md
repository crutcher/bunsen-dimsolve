* [rank](rank/) - Rank is exact, not structural
* [free](free/) - The free variables can differ between levels
* [cancelled](cancelled/) - A coefficient that cancels is no edge
* [repeated](repeated/) - An unknown that occurs more than once in its equation is a block of one at L2
* [product](product/) - A product of unknowns against given values is not affine
* [chained](chained/) - Two blocks in two rounds
* [order](order/) - In path order
* [reads](reads/) - An equation reads a variable where it occurs, whatever its coefficient
* [constant_determinant](constant_determinant/) - A determinant that is a constant
* [stage](stage/) - A block condition decided by its determinant's numerator in lowest terms
* [lowest_terms](lowest_terms/) - A block's stage is its determinant's in lowest terms
* [denominator](denominator/) - A block's stage is its determinant's numerator's
* [rests](rests/) - A block condition whose block reads a variable bound only at the call
* [constant_term](constant_term/) - A term that reads only constants is its value in a coefficient, not a symbol
* [divisor](divisor/) - A divisor inside a block's coefficient is nonzero by its operator's requirement
* [cancelled_divisor](cancelled_divisor/) - A divisor inside terms that cancel is still checked
* [zero_divisor](zero_divisor/) - A coefficient with no value as a rational function makes its equation not affine
* [bound](bound/) - A block's values and its terms meet the bound
* [taint](taint/) - A block at the call that reads a tainted value reports no determinacy
* [factored_taint](factored_taint/) - One that an implementation may factor at instantiate
* [power_limit](power_limit/) - Powers past the exponent limit in coefficients, over parameters
* [power_call](power_call/) - Over a value read at the call
