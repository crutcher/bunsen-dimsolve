# The levels

A group for each level, [`l0/`](l0/) to [`l5/`](l5/), which opens with the spec's example of what the level adds
([`levels.md`](../../spec/levels.md)).

Beside them, what a level cuts: every operator and relation above L0, over values bound, evaluated forward and solved
at L0 as at L5 (`forward_evaluation`); a term above the level over unknowns left unbound, beyond profile at L1 before
the under-determined part, and `undetermined` at L4 (`max_of_unknowns`). And what no level solves: a product of
unknowns with nothing to pin either (`unpinned_product`), an unknown that only a yield reads (`yield_only`), and a
polynomial, which only the `monomial` extension takes (`polynomial`).
