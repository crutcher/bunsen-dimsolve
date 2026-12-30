# caliper-contracts: the Haskell reference implementation

A plain transcription of the specification in [`../spec/`](../spec), favouring obvious correctness over speed. It is
the implementation expected results are blessed from, and the one the Rust and TypeScript trials are checked against.
The plan, and its milestones, are in [issue #17](https://github.com/zspacelabs/caliper-contracts/issues/17).

The module map is in the `Caliper` module's documentation (`src/Caliper.hs`).

## Building and testing

GHC 9.4 and cabal 3.12 ([ghcup](https://www.haskell.org/ghcup/)), from this directory:

```sh
cabal build all --enable-tests --ghc-options=-Werror
cabal test all --test-show-details=direct   # the unit and property tests, then the doctests
cabal haddock --haddock-all
fourmolu --mode check app src test          # the formatter's settings are in fourmolu.yaml
```

The `doctests` test suite runs every `>>>` example in the Haddock comments.
