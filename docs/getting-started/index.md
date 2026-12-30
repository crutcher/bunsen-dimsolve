# What caliper-contracts does

::: info An outline
This group is an outline. It will hold a first contract, written step by step, and how to run it.
:::

A **shape contract** describes the shapes a function accepts and the shapes it yields, in terms of unknown
dimensions. caliper-contracts takes a contract and the shapes observed at a call, and gives one of:

- **accepted**: the values of the unknowns, the *witness*, and the evaluated yielded shapes;
- **rejected**: the observed shapes don't fit, and the rejection names the constraint that failed;
- **beyond profile**: solving the contract needs more than this implementation's profile, and the answer names what.

A first contract: a convolution's output size, from its input size.

<Snippet case="forward" at="L0" />

To run it with the reference, from `haskell/`:

```sh
cabal run caliper -- run ../conformance-v1/docs/forward.yaml --profile L0
```
