# The wrapper-count spectrum of simply typed lambda terms

[Read the paper (PDF)](paper/paper.pdf) · [Editable LaTeX](paper/paper.tex) · [LaTeX package (ZIP)](https://github.com/mhenglein/TLCA-26-decreasing-measures/raw/main/paper/paper-source.zip) · [Lean proof](formal/FrontierResearch/Spectrum.lean) · [Review and reproduction](docs/review.md)

**Which wrapper counts can occur at a fixed longest β-reduction length?** For every pair of natural numbers $(n,w)$, a finite test decides whether a simply typed term has both $L=n$ and $W=w$. Every accepted pair has a closed witness if the result type can vary.

The question comes from [TLCA 26](https://tlca.di.unito.it/opltlca/opltlcasu33.html), posed by Gödel and submitted by Henk Barendregt. We study [Barenbaum and Sottile’s original wrapper count](https://doi.org/10.4230/LIPIcs.FSCD.2023.11). De Vrijer gave an exact estimate in 1987. [Sottile’s modified count](https://cristiansottile.ar/sottile_phd-thesis.pdf) also equals $L$. The original count can be much larger.

## Results

- **Complete test.** If $(n,w)$ occurs, an open witness of at most $9w^2+18w+1$ syntax nodes suffices. Theorems 6B and 6C prove this cutoff and bound the types needed for enumeration. [The Lean statement](formal/FrontierResearch/Spectrum.lean#L389) uses the same term for the longest path and the memory sweep.
- **Sharp gaps.** For $n\ge 1$, the only counts from $2^{n-1}$ through $2^n-1$ are $2^{n-1}+2^i-1$ for $0\le i<n$. Theorem 6A proves a further gap just below this interval. At length six, **29 and 31 occur, and 30 is impossible**.
- **Arithmetic follow-up.** Put $P=w+1$. For $256P\ge63\cdot2^n$, a [bit test](notes/arithmetic.md#the-test) decides membership in linear time in the binary input size. Just below one quarter, the only possible ratios $P/2^n$ in $[63/256,1/4)$ are $63/256$ and $255/1024$. The [Lean filter](formal/FrontierResearch/ArithmeticFilter.lean) also covers a growing initial interval and every query through length nine. [C016](research/claims/C016.md) is separate from the paper.
- **[A wider range on paper](research/work/occurrence-arithmetic/band.md).** The linear-time test now reaches $256P\ge59\cdot2^n$. At the lower endpoint the shifted count 59 occurs at length eight even though the product construction misses it. The new proof uses the earlier Lean lemmas and a separate written argument.
- **Lower counts.** [Exact tables](research/work/occurrence-arithmetic/rows.md) now reach [length 15](research/work/occurrence-arithmetic/fifteen.md). At this length 5,031 shifted prices $P=W+1$ occur and the first gap above 15 is 2,783. For $n\ge16$ and $P<4987\cdot2^{13(n-16)/20}$, the [initial interval theorem](research/work/occurrence-arithmetic/interval.md) gives feasibility exactly when $P>n$. The proof gives a slightly wider bound using twenty rounded coefficients. These are written proofs with finite checks.
- **Limits.** A fast arithmetic rule across the remaining gap between the two ranges is open. A [closed term with 32 nodes](research/work/occurrence-arithmetic/README.md) realizes $(10,178)$, the first pair deferred by the filter. A [direct check](research/work/occurrence-arithmetic/witness.py) explores all 138 reduction states and computes the wrapper count separately. The exact fallback still has a list of types doubly exponential in the cutoff. The [cost of comparing two terms](research/claims/C008.md) is a separate question.

| Longest length | All possible wrapper counts |
| ---: | --- |
| 0 | 0 |
| 1 | 1 |
| 2 | 2, 3 |
| 3 | 3, 4, 5, 7 |
| 4 | 4–9, 11, 15 |
| 5 | 5–17, 19, 23, 31 |
| 6 | 6–21, 23–27, 29, 31–33, 35, 39, 47, 63 |

[Complete lists through length nine](results/E003.json) · [Independent witness checks](experiments/records/E003.md)

## Check the result

[Arithmetic verification](reviews/arithmetic.md) · [Paper verification](reviews/typesetting.md) · [Full repository (ZIP)](https://github.com/mhenglein/TLCA-26-decreasing-measures/archive/refs/heads/main.zip)

The [earlier review package (ZIP)](https://github.com/mhenglein/TLCA-26-decreasing-measures/archive/88a33193f0d371509919cc5a5f9f684e71e4e117.zip) and [its receipt](results/spectrum-review.json) preserve the earlier typesetting and its Lean sources.

With Git, Python 3.12.5 and Lean 4.33.1 with Lake, run from a clean checkout.

```sh
output_root="$(mktemp -d)"
LEAN_NUM_THREADS=2 python3.12 scripts/reproduce.py --formal --output "$output_root/verification"
```

With Tectonic 0.17.0, rebuild the PDF and standalone LaTeX package from the repository root. Add `--check` to verify both files without replacing them.

```sh
python3.12 scripts/build_paper.py
```

See the [reproduction guide](docs/review.md), [executable examples](formal/SpectrumExamples.lean), [proof map](formal/README.md), [axiom inventory](formal/audit.json) and [internal review](reviews/academic.md). The project has 318 audited theorems in 49 library modules. Run the [arithmetic examples](formal/ArithmeticExamples.lean) after building the library, or try the standalone filter with `python3.12 experiments/arithmetic.py --query 6 22`. An `UNKNOWN` answer defers to C014. The [source map](sources/README.md) records prior credit and limits on the priority search.

This AI-assisted working paper has had internal review. External peer review and priority remain open. The [research state](STATE.md) and [registry](research/INDEX.md) cover the observation hierarchy, [later budgets](research/claims/C011.md), comparisons and remaining questions. The spectrum result addresses one precise part of TLCA 26.
