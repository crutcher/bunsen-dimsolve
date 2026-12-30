* [names_and_relations](names_and_relations/) - Names defined twice, undefined or out of order, and relations out of place
* [malformed_memberships](malformed_memberships/) - Memberships that break their rules: classes, bounds, residues and words
* [malformed_residues](malformed_residues/) - A `rem` is checked against its `mod` only where the `mod` is good
* [empty_params](empty_params/) - An empty `params` still needs instances
* [malformed_invocations](malformed_invocations/) - Invocations that name a missing instance, or give the wrong shapes
* [invalid_instances](invalid_instances/) - An instance with bad values is invalid alone, and the case stays valid
* [zero_divisors](zero_divisors/) - A divisor that is always 0 is a problem, unless a guard excuses it
* [failing_constant_checks](failing_constant_checks/) - Rules and declared requirements over constants alone, decided at resolve
* [passing_constant_checks](passing_constant_checks/) - Checks over constants that hold are decided at resolve, and never again
* [constants_past_bound](constants_past_bound/) - A constant past the bound is a problem, where forward evaluation reaches it
* [partial_results](partial_results/) - A constant sum or product with a partial result past the bound
* [requirement_guards](requirement_guards/) - A requirement under a guard holds only where its guard does
