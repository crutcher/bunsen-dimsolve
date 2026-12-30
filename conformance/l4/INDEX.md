* [forward](forward/) - Piecewise terms over values already bound are evaluated forward, with no split
* [split](split/) - levels.md's abs, split into two cases
* [guards](guards/) - An abs in an equality rule, split after k is bound by inversion
* [ties](ties/) - A max and a min of two multiples of a variable, each one-to-one
* [parameters](parameters/) - An if over a parameter
* [lowest](lowest/) - Lowest level first
* [open](open/) - A case left under-determined
* [free](free/) - A variable that no equation reads is undetermined, as at L3
* [guarded_block](guarded_block/) - A block condition with no value at instantiate is passed over
* [guarded_division](guarded_division/) - A division under an if
* [undecided](undecided/) - A case that fails only by its way is undecided, not refuted, and a case that…
* [undecided_none](undecided_none/) - When no case holds, an undecided case may still hold a solution its way didn't…
* [undecided_zero](undecided_zero/) - A zero quotient over a zero numerator, undecided
* [constant_guards](constant_guards/) - A guard true of constants is left out of its piece's guards
* [one_piece](one_piece/) - When the guards false of constants leave one piece, there is no split
* [cases_parting](cases_parting/) - A cases failure parts at the first split where the taken cases' pieces differ
* [later_guards](later_guards/) - Guards read with later splits' pieces
* [free_union](free_union/) - Free variables as the union over failing cases
* [call_guard_conditions](call_guard_conditions/) - A guard over a call-time value drops no case at instantiate
* [vacuous_cases](vacuous_cases/) - Vacuity per case
* [vacuous_numerator](vacuous_numerator/) - A zero quotient over a call-time numerator doesn't drop its case
* [internal_split](internal_split/) - Internal variables never hold back a split
* [internal_gate](internal_gate/) - The under-determined part that decides whether to split is found with the…
