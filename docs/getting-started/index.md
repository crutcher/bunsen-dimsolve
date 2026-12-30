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

<Snippet case="levels/l0/conv_forward" at="L0" />

It is a case of the conformance corpus, the folder `conformance/levels/l0/conv_forward/`: the contract in `contract.yaml`, its
instance in `instances.yaml`, and a test, the shapes of one call, in `tests/fits.yaml`. To run it with the
reference, from `haskell/`:

```sh
cabal run caliper -- run ../conformance/levels/l0/conv_forward --profile L0
```
