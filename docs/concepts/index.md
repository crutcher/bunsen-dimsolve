# Stages and outcomes

::: info An outline
This group is an outline. The stages are specified in
[`spec/stages.md`](https://github.com/zspacelabs/caliper-contracts/blob/main/spec/stages.md), and these pages will explain them.
:::

A case document goes through these stages, each with its own outcomes:

| Stage | Takes | Gives |
|----|----|----|
| Read | the YAML document | the tree, or read's problems |
| Resolve | the tree | the system: names, terms, equations and checks, or resolve's problems |
| Determine | the system and a profile | which equation binds which unknown, or beyond profile, or undetermined |
| Instantiate | the parameters' values | an instance, or why it is invalid, refused or unsolvable |
| Invoke | an instance and the observed shapes | the witness and the yielded shapes, or the rejection |

Later pages will cover witnesses (public and internal variables), profiles (levels, extensions and guarantees) and
strategies.
