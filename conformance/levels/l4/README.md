# L4: cases

A piecewise term is a different formula in different regions: |x| is x where x ≥ 0, and −x where x < 0. The solver
splits the contract into one case per piece, solves each case with L3, and at each call keeps the case whose
conditions hold.

> [!TIP]
> **Solves**
> - Each piece, on its own, is solvable at L3.
> - At each call, exactly one case fits the observed sizes. Memberships like `ge: 1` often rule out the others.

> [!WARNING]
> **Not at this level**
> - A piece that drops an unknown. Where `h ≥ w`, `max(h, w)` is just `h`, and that case says nothing about `w`.
> - A case the solver can't decide. If a case's way divides by a value that turns out to be 0, the case may still
>   hold another solution, so the call is rejected even when another case fits. Declare memberships that rule the
>   case out: here, `c ≥ 0` removes it.

> [!NOTE]
> **Cost**
> This is the expensive one. Every split multiplies the number of cases, so k terms with two pieces each give up to
> 2ᵏ cases, and every case runs on every call. When two cases both fit, the call is rejected as ambiguous, and you
> find out only at a call.

5 gives w = 9 or −1, and ge: 1 leaves 9. 3 gives 7 and 1, both legal: ambiguous.

[](abs_split/ "embed")

Two splits, four cases, all run at each call.

[](two_abs/ "embed")

The case h ≥ w says nothing about w.

[](dropped_unknown/ "embed")

two_solutions has two solutions, and the case c = −4 divides by c + 4 = 0, so the call is rejected. one_solution has one solution.

[](undecided_case/ "embed")

Read the unknowns first, and the piecewise term is a free check.

[](../l0/max_check/ "embed")

## What the other cases pin

Piecewise terms over solved values, checks at every level from L0 (`forward_evaluation`); an `$abs` split into two cases, with one case, two and none holding (`abs_split`); a `$max` and a `$min` whose ties go to the first argument (`tie_breaking`); inversion before any split (`inversion_before_split`); an `$abs` in a rule, with no case taken (`abs_in_rule`). What L4 can't solve: a variable nothing reads (`unread_variable`), and a case that leaves its variable open (`case_left_open`). Parameters and guards: an `$if` over a parameter (`parameter_guard`); guards that constants decide (`constant_guards`), leaving one piece (`one_piece`); a division under an `$if`, checked where it is reached (`guarded_division`); a block under a guard (`guarded_block`); a guard read at the call (`call_time_guard`); the free variables of an unsolvable instance, over its cases (`free_union`); a case no input satisfies, dropped (`vacuous_cases`), and a zero quotient left to the call (`vacuous_numerator`). Deciding among cases: a case that can't follow its way (`undecided_case`), zero over zero (`undecided_zero_quotient`), and an undecided case when none holds (`undecided_none_holds`); where the cases taken part (`cases_parting`); guards read with later choices (`later_guards`). Internal variables, which hold back no split (`internal_split`) and don't count in deciding one (`internal_gate`).
