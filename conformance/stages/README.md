# The stages: read, resolve, instantiate

A case document goes through these stages, each with its own outcomes ([`stages.md`](../../spec/stages.md)):

| Stage | Takes | Gives |
|----|----|----|
| Read | the YAML document | the tree, or read's problems |
| Resolve | the tree | the system: names, terms, equations and checks, or resolve's problems |
| Determine | the system and a profile | which equation binds which unknown, or beyond profile, or undetermined |
| Instantiate | the parameters' values | an instance, or why it is invalid, refused or unsolvable |
| Invoke | an instance and the observed shapes | the witness and the yielded shapes, or the rejection |

The groups here pin what [read](read/), [resolve](resolve/) and [instantiate](instantiate/) keep and refuse, whatever
the level. What determine gives is each level's, under [`levels/`](../levels/), and every case's tests invoke it.
