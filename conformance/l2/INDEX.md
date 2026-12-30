* [repeated_unknown](repeated_unknown/) - An unknown that occurs twice in one dim
* [chained_blocks](chained_blocks/) - Two blocks, the second waiting on the first
* [block_order](block_order/) - Two blocks in one round, in path order
* [rank](rank/) - A dim that repeats another, scaled
* [free_by_level](free_by_level/) - Free variables that differ between levels
* [cancelled_coefficient](cancelled_coefficient/) - An unknown whose coefficient cancels
* [constant_term](constant_term/) - A term over constants counts as its value
* [zero_coefficient_cycle](zero_coefficient_cycle/) - An unknown written with a coefficient of 0
* [product_of_unknowns](product_of_unknowns/) - A product of unknowns, beyond L2
* [constant_determinant](constant_determinant/) - A block that is never singular
* [cancelled_call_term](cancelled_call_term/) - A call-time term that cancels out of a coefficient
* [cancelled_call_factor](cancelled_call_factor/) - A call-time factor that cancels out of a coefficient
* [call_time_denominator](call_time_denominator/) - A determinant whose denominator is known only at the call
* [call_time_rests](call_time_rests/) - A block decided at the instance, though it reads a call-time value
* [parameter_divisor](parameter_divisor/) - A parameter as a divisor in a block's coefficient
* [cancelled_divisor](cancelled_divisor/) - A divisor in terms that cancel is still checked
* [zero_divisor](zero_divisor/) - A coefficient with no value
* [tainted_block](tainted_block/) - A block that reads a failed value reports nothing more
* [tainted_given_dim](tainted_given_dim/) - A block that reads a size of 0
* [block_past_bound](block_past_bound/) - A block's values and terms are held to the bound
* [exponent_limit](exponent_limit/) - Powers past the exponent limit in a coefficient
* [exponent_limit_call](exponent_limit_call/) - A power past the exponent limit, over a value known at the call
