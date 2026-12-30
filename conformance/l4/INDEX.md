* [forward_evaluation](forward_evaluation/) - Piecewise terms over solved values are only checks
* [abs_split](abs_split/) - An absolute value split into two cases
* [tie_breaking](tie_breaking/) - A max and a min whose ties go to the first argument
* [inversion_before_split](inversion_before_split/) - Inversion comes before any split
* [abs_in_rule](abs_in_rule/) - An absolute value in a rule, split once its other side is known
* [unread_variable](unread_variable/) - A variable nothing reads is undetermined, before any split
* [case_left_open](case_left_open/) - A case that leaves its variable open, beyond L4
* [parameter_guard](parameter_guard/) - An if over a parameter, decided per instance
* [constant_guards](constant_guards/) - Guards that constants decide are dropped before the solve
* [one_piece](one_piece/) - An if that constants decide is no split
* [guarded_division](guarded_division/) - A division under an if is checked only where it is reached
* [guarded_block](guarded_block/) - A block under a guard, whose condition may have no value
* [call_time_guard](call_time_guard/) - A guard read at the call drops no case at instantiate
* [free_union](free_union/) - An unsolvable instance frees what every failing case frees
* [vacuous_cases](vacuous_cases/) - A case that no input can satisfy is dropped at instantiate
* [vacuous_numerator](vacuous_numerator/) - A zero quotient over a numerator known at the call is left to the call
* [undecided_case](undecided_case/) - A case that can't follow its way to a value blocks acceptance
* [undecided_zero_quotient](undecided_zero_quotient/) - Zero over zero leaves a case undecided
* [undecided_none_holds](undecided_none_holds/) - An undecided case keeps a variable from being ruled out
* [cases_parting](cases_parting/) - A rejection names the split where the cases taken part
* [later_guards](later_guards/) - A case's guards are read with its own later choices
* [internal_split](internal_split/) - Internal variables don't hold back a split
* [internal_gate](internal_gate/) - An internal variable doesn't count when deciding to split
