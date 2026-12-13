# Upper-half spectrum review, 13 December 2026

These are internal agent readings for [C012](../research/claims/C012.md), recorded by the integrator. They cover the statement and proof, independently of historical priority.

## Mathematical objections

A mathematical reviewer reading the definitions without Lean found no counterexample. They identified a required step. A trace child is not the same thing as a syntax subterm. The argument of a used cut survives as a syntax subterm of the residual, possibly under binders. Showing only that maximum traces have maximum children would leave a gap here.

Theorem 6 now proves the syntax statement. Finishing a maximal used redex's body and trailing arguments would cost additional steps. Its argument already accounts for all but the head step. Hence those other parts are normal. Every prefix containing the cut accounts for the full length and therefore has the full price. The context argument comes from the proof of C006. The upper-half induction does not assume the numerical second-largest result.

In the unequal-length case with nonmaximal residual, the residual and argument each contribute a leading power and one smaller power. Strictly exceeding the threshold forces one of those two smaller powers to fill the next place. This handles the case without any assumption that the two children can be chosen independently.

## Lean reading

A separate reviewer read the proof through 07f9366 without editing or building. They accepted the application and substitution arguments in app_peak, peak_sub and arg_peak, including the neutral spine. They also checked unequal, band, the witness and both directions of upper_iff. The shifted variable w in the Lean theorem means Fₖ + 1. The fixed context and variable result type matter for the transfer from Profiles. The source interpretation for the original W remains the [separate bridge](../notes/sweep-map.md).

## Independent finite checks

The [reproducible test](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/12#issuecomment-7673559664) used the full β graph on the existing 22,560 sources through ten nodes. It found no violation among 22,364 upper-half cases at eligible budgets through three. It checked 108,233 syntax subterm occurrences across 11,234 nonnormal maxima. All 135 extra closed witnesses passed. These checks are finite. No complete description below the threshold follows.
