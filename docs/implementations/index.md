# Profiles and checks

::: info An outline
This group is an outline. It will give each implementation's CLI and API.
:::

Every implementation runs the same [conformance corpus](https://github.com/zspacelabs/caliper-contracts/blob/main/conformance/README.md).
A case outside an implementation's profile is reported as skipped, with the reason.

| Implementation | Role | Levels | Extensions |
|----|----|----|----|
| [Haskell](https://github.com/zspacelabs/caliper-contracts/tree/main/haskell) | The reference: its results are the corpus's | L0 to L5 | `latent` |
| [Rust](https://github.com/zspacelabs/caliper-contracts/tree/main/rust) | A trial, built from the spec's text alone; the core builds for wasm | L0 to L5 | `latent` |
| [TypeScript](https://github.com/zspacelabs/caliper-contracts/tree/main/typescript) | A trial, built from the spec's text alone; the core has no Node APIs | L0 to L5 | `latent` |

Each tree's checks are listed in
[`AGENTS.md`](https://github.com/zspacelabs/caliper-contracts/blob/main/AGENTS.md#checks).
