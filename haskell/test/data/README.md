# The reference's own test cases

Cases in the corpus's form ([`format.md`](../../../spec/format.md#the-corpus)) that the reference's tests read
through `Caliper.Testing.Corpus`'s `dataCase` and `dataResult`, and that no runner checks as part of the corpus.

- `all_features/` uses every feature of the case format in one contract. Its tests pin what read, resolve, the
  signature, the plan and instantiate give for it, and its result at its level, `L2 + latent`.
