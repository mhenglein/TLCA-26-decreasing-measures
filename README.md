# The wrapper-count spectrum of simply typed lambda terms

[Read the paper (PDF)](paper/paper.pdf) · [Editable LaTeX](paper/paper.tex) · [LaTeX package (ZIP)](https://github.com/mhenglein/TLCA-26-decreasing-measures/raw/main/paper/paper-source.zip) · [Lean proof](formal/FrontierResearch/Spectrum.lean) · [Review and reproduction](docs/review.md)

**Which wrapper counts can occur at a fixed longest β-reduction length?** For every pair of natural numbers $(n,w)$, a finite test decides whether a simply typed term has both $L=n$ and $W=w$. Every accepted pair has a closed witness if the result type can vary.

The question comes from [TLCA 26](https://tlca.di.unito.it/opltlca/opltlcasu33.html), posed by Gödel and submitted by Henk Barendregt. We study [Barenbaum and Sottile’s original wrapper count](https://doi.org/10.4230/LIPIcs.FSCD.2023.11). De Vrijer gave an exact estimate in 1987. [Sottile’s modified count](https://cristiansottile.ar/sottile_phd-thesis.pdf) also equals $L$. The original count can be much larger.

## Results

- **Complete test.** If $(n,w)$ occurs, an open witness of at most $9w^2+18w+1$ syntax nodes suffices. Theorems 6B and 6C prove this cutoff and bound the types needed for enumeration. [The Lean statement](formal/FrontierResearch/Spectrum.lean#L389) uses the same term for the longest path and the memory sweep.
- **Sharp gaps.** For $n\ge 1$, the only counts from $2^{n-1}$ through $2^n-1$ are $2^{n-1}+2^i-1$ for $0\le i<n$. Theorem 6A proves a further gap just below this interval. At length six, **29 and 31 occur, and 30 is impossible**.
- **Limits.** The list of types in the fallback alone grows doubly exponentially in the cutoff. A fast arithmetic description of the whole lower half remains open. The [cost of comparing two terms](research/claims/C008.md) is a separate question.

| Longest length | All possible wrapper counts |
| ---: | --- |
| 0 | 0 |
| 1 | 1 |
| 2 | 2, 3 |
| 3 | 3, 4, 5, 7 |
| 4 | 4–9, 11, 15 |
| 5 | 5–17, 19, 23, 31 |

## Check the result

[Current verification record](reviews/typesetting.md) · [Full repository (ZIP)](https://github.com/mhenglein/TLCA-26-decreasing-measures/archive/refs/heads/main.zip)

The [earlier review package (ZIP)](https://github.com/mhenglein/TLCA-26-decreasing-measures/archive/88a33193f0d371509919cc5a5f9f684e71e4e117.zip) and [its receipt](results/spectrum-review.json) preserve the previous typesetting and the same Lean sources.

With Git, Python 3.12.5 and Lean 4.33.1 with Lake, run from a clean checkout.

```sh
output_root="$(mktemp -d)"
LEAN_NUM_THREADS=2 python3.12 scripts/reproduce.py --formal --output "$output_root/verification"
```

With Tectonic 0.17.0, rebuild the PDF and standalone LaTeX package from the repository root. Add `--check` to verify both files without replacing them.

```sh
python3.12 scripts/build_paper.py
```

See the [reproduction guide](docs/review.md), [executable examples](formal/SpectrumExamples.lean), [proof map](formal/README.md), [axiom inventory](formal/audit.json) and [internal review](reviews/academic.md). The project has 245 audited theorems in 31 library modules. The [source map](sources/README.md) records prior credit and limits on the priority search.

This AI-assisted working paper has had internal review. External peer review and priority remain open. The [research state](STATE.md) and [registry](research/INDEX.md) cover the observation hierarchy, [later budgets](research/claims/C011.md), comparisons and remaining questions. The spectrum result addresses one precise part of TLCA 26.
