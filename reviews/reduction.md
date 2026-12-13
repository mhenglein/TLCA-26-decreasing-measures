# Adversarial checks of the reduction, 13 December 2026

## Comparison proof

A separate read-only Codex reviewer challenged the probe argument at 3d1cfa1. The initial objection was that replacing the two atomic variables by functions cannot respect their original type. This would be correct for a fixed original typing. The construction first substitutes a common function type for the atom throughout the original derivation. The reviewer checked expand_type, probe_type, gap and separated and withdrew the typing objection. The probes have a common fixed result type. The conclusion applies to all-step ranks with the stated bound. It does not follow from a lower bound on the cost of normalization alone.

The reviewer requested a growth calculation, a size bound, identification of the selected variable with the Boolean answer, and an explanation of the encoding cost. Growth at b62191f supplies the first two conditional on the source bound. The paper gives the Boolean and size arguments, including the distinction between Curry syntax and expanded type trees. The comparison proof uses ordinary β confluence for the source and does not use an assumed longest-path evaluator to construct the rank.

## Wrapper and use tests

An early proposed proof equated the count with the length of an arbitrary memory reduction. On I(I x), reducing the inner identity first leaves a stored x. The outer contraction copies that memory. Two contractions leave three wrappers. This is now a negative control in E001. The corrected proof counts the endpoint.

A used cut can become erasing after a step in its body. The term (λx.(λy.f)x)(I f) exercises this case. Comparing the old and new tags alone loses track of a unit of argument cost. The corrected descent argument charges the erased subterm after instantiation. The experiment verifies all immediate reducts, including this one.

## Experiments

The initial independent Python implementation at 7b3e405 used a search for repeated redexes of a degree. It also tested strictness only at budget zero and tested one direction of the extremal criteria. The integrator replaced this with a structural sweep of the original redexes, preserved memory order on rewrapping, compared trace lengths against full β graphs and checked every listed budget and both equivalences. E001 now compares all stored fields. The through-memory and distinct-payload controls expose the reversal risk. The larger corpus includes the original one as a prefix by size.

E002 independently enumerates all possible β reducts of each test. Both argument orders matter. Checking only one orientation would not establish incomparability. These bounded checks do not certify universal results.
