# Costs and habits

## What each level costs, roughly

The solver works out at compile time which equation binds which unknown, so each call runs a fixed sequence of
steps. The cost grows with what you write: the size of each block of equations solved together, and the number of
piecewise terms that have to be split.

| Level | Solver idea | Work at each call | Grows with | What a call can fail on |
|----|----|----|----|----|
| L0 | Read, then compute and check | one evaluation per dim | the contract's size | a check: an observed size that doesn't match |
| L1 | Undo one equation at a time | a straight line of arithmetic | the number of unknowns | a divisor of 0; a result that isn't an integer |
| L2 | Gaussian elimination | about n³ steps per block of n | the size of the largest block | a singular block; a fraction where an integer is needed |
| L3 | Split into quotient and remainder | two more unknowns per division | the number of divisions | a remainder out of range |
| L4 | One case per piece | every case, every call | 2ᵏ for k splits | no case fits; two cases fit (ambiguous) |
| L5 | Exact roots and logs | an integer root or log | the size of the numbers | no exact root or log |

A rough guide, not a promise. Exact rationals can grow large during elimination, and an implementation's own
strategies may do more of the work ahead of time.

### Checks happen as early as their values are known

A condition on constants is checked when the contract compiles. A condition on parameters, such as `tile ≠ 0` to
divide by it, is checked once for each instance. Only conditions on observed sizes wait for a call. Moving a value
from the observed shapes into the parameters moves its checks earlier, and they run once instead of on every call.

## Habits that keep contracts cheap

- **Read each unknown once, directly.** An unknown that stands alone in some dim costs nothing, and makes every
  other appearance of it a check.
- **Solve forward.** Accept the input size and yield the computed one. A formula with rounding that can't be undone
  is free in that direction.
- **Count independent dims.** You need at least one dim that says something new for each unknown. Repeating a dim
  adds nothing.
- **Keep the remainder.** With a division, keep the quotient and the remainder together, or read the dividend
  elsewhere.
- **Bind before you branch.** Each `$min`, `$max`, `$abs` or `$if` over an unknown that isn't known yet doubles the
  cases on every call. Over known values it is one evaluation.
- **State signs and bounds.** A membership like `ge: 1` picks a square root, and rules out the wrong case of an
  `$abs`, at no cost.
- **Hide what you don't need.** A factor you never read back can be `witness: internal`. Under `latent`, the solver
  only checks that it exists.
- **Move constants into parameters.** A condition on a parameter is checked once for each instance, not on every
  call.
