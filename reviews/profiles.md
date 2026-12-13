# Review of the cost profiles, 13 December 2026

The integrator recorded the independent readings and the separate checks below. The claim is [C011](../research/claims/C011.md), Corollary 1 of the working paper.

## Mathematical reading

A separate Codex reader, working from the definitions without opening Lean, found no counterexample. They derived the reverse direction with nested identities. For the forward direction they combined the long branches at a fresh neutral head and accounted for the short branches by their stabilized costs. The paper uses just the one-level case and iterates it. Removing a level from each positive argument would lose too much when several arguments are active. For example, two copies of I x under a neutral head have constant cost two. Removing both cuts leaves zero. One independent I I restores the required cost one.

The runner-up for the sequence after subtracting k is the original 3 · 2ⁿ⁻² − 1 at remaining length n ≥ 2. The actual budget-k price has the additional k. The formula and both witnesses are checked in Profiles.gap and Profiles.top_two.

## Lean reading

An independent Codex reviewer read Profiles.lean through the proof at 42dc770. They checked that the fresh head combines any two result types in the same context. In the tail of a variable spine, the typing witness for the already consumed prefix supplies the argument typings. The reviewer accepted both directions of the shift, the common witness for all later budgets, the use of Eval.isolated and the two witnesses for remaining length at least two. The closed witnesses also work when the ambient context supplies no term of base type. The reviewer did not run a build.

## Integrator checks

- The combined local audit with Lean 4.33.1 passed for 221 public declarations across 24 modules. The six new theorems use only standard logical axioms already present in the project.
- [The supplemental script and results](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/12#issuecomment-7673341287) cover 5,822 typed sources through nine nodes and 5,121 nonempty shifts. It tests actual shorter terms, including a neutral head with three active arguments, using a full β graph to measure length. The test does not certify arbitrary contexts or budgets.
- The result puts no restriction on the type of the shorter witness. It leaves the original spectrum question open. It makes no claim about global adaptive queries or priority.
