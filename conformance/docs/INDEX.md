* [conv_forward](conv_forward/) - A convolution's output size, computed from its input
* [max_check](max_check/) - A max of unknowns already read, which is only a check
* [known_factor](known_factor/) - A product of unknowns, solved once one factor is known
* [tiled_dim](tiled_dim/) - A padded, tiled dim, solved for its number of tiles
* [repeated_unknown](repeated_unknown/) - An unknown that occurs twice in one dim
* [sum_diff](sum_diff/) - Two unknowns in both dims, solved together
* [repeated_dim](repeated_dim/) - A dim that repeats another, which pins nothing more
* [div_mod](div_mod/) - A division with both its quotient and its remainder observed
* [div_check](div_check/) - A division of a size already read, which is only a check
* [lost_remainder](lost_remainder/) - A quotient alone, which leaves its remainder open
* [conv_backward](conv_backward/) - A convolution's input size, solved from its output
* [abs_split](abs_split/) - An absolute value, split into its two cases
* [two_abs](two_abs/) - Two absolute values, split into four cases
* [dropped_unknown](dropped_unknown/) - A max with a piece that drops an unknown
* [undecided_case](undecided_case/) - A case the solve can't decide, which blocks the call
* [exact_root](exact_root/) - A square, undone by an exact root
* [exact_log](exact_log/) - A power of 2, undone by an exact log
* [unsigned_square](unsigned_square/) - A square of an unknown whose sign isn't declared
* [product_of_unknowns](product_of_unknowns/) - A product of two unknowns, with nothing to pin either
* [yield_only](yield_only/) - An unknown that only a yield reads
* [polynomial](polynomial/) - A polynomial in one unknown, which no level solves
* [hidden_product](hidden_product/) - A product of internal unknowns, sealed by its value
* [hidden_sum](hidden_sum/) - A sum of internal unknowns, sealed with its gaps
* [redundant_max](redundant_max/) - A max that bounds make redundant: max(h, 1) is h
* [product_and_ratio](product_and_ratio/) - A product and a quotient of the same two unknowns
