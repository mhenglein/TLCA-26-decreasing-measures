# Research state, 15 December 2026

Read the [problem](research/problem.md), [paper](paper/paper.pdf), [registry](research/INDEX.md) and [verification boundaries](formal/README.md). The original plan is preserved [here](research/PLAN.md). Registry status describes evidence for a statement, independently of whether it is new.

## Full spectrum

[Q003](research/questions/Q003.md) is resolved by [C014](research/claims/C014.md). Theorems 6A–6C give a uniform lower-half gap, a quadratic bound on witness size as a function of W, and a terminating test for every pair (L, W). The proof covers open and closed terms with a varying result type. Read the [Lean statement](formal/FrontierResearch/Spectrum.lean), [examples and failed shortcuts](notes/spectrum.md) and [independent reviews](reviews/spectrum.md). The general test can require enormous resources. The original direct checks computed lists through five and selected length-six queries.

## Faster arithmetic membership

[Issue 12](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/12) and [C016](research/claims/C016.md) extend the result. With $P=W+1$, increment and multiplication at exactly $n$ increments characterize feasibility whenever $256P\ge63\cdot2^n$. The [Lean filter](formal/FrontierResearch/ArithmeticFilter.lean) uses a fixed set of bit tests and divisors, and covers an additional [initial interval](notes/arithmetic.md#initial-intervals). The single-query linear bit bound is an ordinary proof. The exact fallback remains C014.

[Exact tables](research/work/occurrence-arithmetic/rows.md) now reach [length 15](research/work/occurrence-arithmetic/fifteen.md). At this length 5,031 shifted prices $P=W+1$ occur and the first gap above 15 is 2,783. For $n\ge16$ and $P<4987\cdot2^{13(n-16)/20}$, the [initial interval theorem](research/work/occurrence-arithmetic/interval.md) gives feasibility exactly when $P>n$. The proof gives a slightly wider bound using twenty rounded coefficients. These are written proofs with finite checks. The [witness replay](research/work/occurrence-arithmetic/verify.py) and [residue certificate](research/work/occurrence-arithmetic/certify.py) address different parts of the proof. The replay covers 11,552 typed witnesses. The first deferred pair is length 16 and wrapper count 4,986, with shifted price 4,987.

A [written extension](research/work/occurrence-arithmetic/band.md) gives a linear bit test for $256P\ge59\cdot2^n$. Product membership is equivalent to feasibility strictly above that boundary. The argument uses C016 and separate occurrence bounds. It has internal review and 10,238 finite comparisons through length 18. The Lean filter is unchanged.

[Complete rows](results/E003.json) through nine have 1, 1, 2, 4, 8, 16, 29, 53, 94 and 169 entries. The full lower range is **open** for a fast arithmetic characterization. At length eight, 47 and 59 are shifted prices outside the product construction. At length ten $W=10$ through $178$ all occur. The [new witness](research/work/occurrence-arithmetic/README.md) uses the length-two argument with shifted price 3 and a length-nine residual with shifted price 176. This settles one of the 57 candidate splits. Can a general rule recognize such occurrences? See [E003](experiments/records/E003.md) and [review](reviews/arithmetic.md).

## Current manuscript

[Issue 16](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/16) covers the journal layout, [LaTeX package](paper/paper-source.zip) and [verification record](reviews/typesetting.md). The article retains the result numbers. Appendix A now contains the proofs of Theorem 7 and Proposition 8. The typesetting revision preserved the original formal library. The [proposed faster certificate check](notes/spectrum-cost.md) and C016 are outside this paper.

## Earlier review copy

[Issue 15](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/15) records the review package. The [formal statements](formal/FrontierResearch/Spectrum.lean#L375) now combine full β paths and relational memory sweeps on the same term. The proof of the translation from the published definition, and the running time estimate for the explicit search, are on paper. See [review findings](reviews/academic.md), [reproduction](docs/review.md) and [publication decisions](docs/publication.md). No external review or priority determination has occurred.

## Established and reconstructed

- The longest β path and the original W are different. Both have prior constructions. We reconstructed the longest-path equations and W from a finite trace built without assuming full β termination. The formal transfer now covers the unrestricted memory relation, confluence and descending typed sweeps. The [priority map](sources/README.md) credits the prior exact measures.
- The numerical interpretation in Dershowitz's presentation agrees with the unpruned cut count for every typing, including across different types. The [Lean review](reviews/lean.md) led to explicit derivation-independence and descent statements.
- The hierarchy, exact upper and lower equality tests and pointwise optimality for the specified observation are proved in Lean. We also proved the second-largest value and a separate natural βη rank. See C001–C007.
- [C011](research/claims/C011.md) transfers all attainable sequences of later costs to shorter terms in the same context. It gives the sharp gap at every budget.
- [C012](research/claims/C012.md) classifies the whole upper half of the attainable counts at each positive length. Each maximum witness has maximum subterms at their own lengths. See the [independent readings](reviews/upper.md). [C013](research/claims/C013.md) adds a sharp gap just below half.
- C008–C009 concern comparison and incomparability. Lean verifies selection, typing, amplification, type trimming, the source bound and the numerical gap under the rank growth condition. The complexity classification and application to normal vectors use ordinary proofs.
- C010 is false. A memory step can duplicate existing wrappers. The [reduction review](reviews/reduction.md) records this and other failed shortcuts.

## Verification and ownership

Issue 1 recorded the original integration on codex/tlca26-core. The basis, envelope and experiment lanes were integrated. The integrator completed the full memory transfer on issue 5. [Issue 6](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/6) tracks independent reviews, exact combined revision and clean reproduction. See the [paper review and responses](reviews/paper.md) and the [follow-up on cost profiles](reviews/profiles.md). The integration record takes precedence over initial lane receipts. The [spectrum checks](notes/spectrum.md) include the complete decision procedure and an independent replay of small positive examples. The three registered experiments are deterministic and bounded. See [E001](experiments/records/E001.md), [E002](experiments/records/E002.md) and [E003](experiments/records/E003.md).

## Required for every paper update

Follow the [permanent publication standard](AGENTS.md#permanent-publication-standard) for every paper, companion and appendix. For each project paper, publish the editable LaTeX, any local dependencies and the matching PDF together on public `main`. Link both files directly from the root README and keep its build command current. Build from clean source, inspect the PDF, then verify both public links and file contents on GitHub before closing the task. Keep prior work, Lean coverage and open questions distinct. See [issue 14](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/14).

## Frontier

The leading [open question](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/11) is whether elementary comparison is possible with no growth restriction, especially for compact ordinal codes. Other gaps include [adaptive observations and faster spectrum computation](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/12) and [priority beyond the bounded search](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/13). None of these is a premise for the sharp bounds. System T recursors need a new argument. The working paper has not had external peer review.
