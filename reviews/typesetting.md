# Publication check for the wrapper-count spectrum

[Article](../paper/paper.pdf) · [Editable source](../paper/paper.tex) · [Standalone source](../paper/paper-source.zip) · [Integration record](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/16)

The comparison uses [the previous article at 48904c5](https://github.com/mhenglein/TLCA-26-decreasing-measures/blob/48904c55b9f8658c086cc009d94416766cbeb361/paper/paper.pdf). This repository has one current project manuscript. Its bibliography and Appendix A are part of the article. The FSCD 2023 paper in `sources/` is a prior work by Barenbaum and Sottile. It remains separate from the LaTeX package.

## Mathematical comparison

The main result is decidability of membership in the complete spectrum. The upper interval and the gap just below it have explicit descriptions. The fallback is a finite search. An efficient arithmetic classification of the entire lower half remains open.

- Compared the 13 previously numbered statements and their labels in the two LaTeX sources after normalizing whitespace and reference commands. All match. The 40 mathematical displays are retained. The five trace equations now occupy separate lines, with the bit convention in the adjoining text.
- Checked the proofs of Theorem 7 and Proposition 8 after moving them to Appendix A. Both match the previous proofs. Section 6 separates the argument for Theorem 6B into demand, typing and size, substitution and simulation.
- The title, project byline, date, nine bibliography entries and 16 citation occurrences are preserved. The article retains the AI disclosure, earlier results and limits on priority. The [prior independent readings](academic.md) and [earlier receipt](../results/spectrum-review.json) refer to their original versions.
- The approved question, Lean sources, dependencies and [axiom inventory](../formal/audit.json) are unchanged. The [proposed faster test](../notes/spectrum-cost.md) remains outside the article.

## Independent internal readings

A fresh AI reader worked from the paper alone and compared the 24-page draft with the earlier 20-page PDF. The reader recovered the bound from $M\le w^2+2w$ and $9M+1$, checked the finite search, fuel, type trimming, closure and examples, and found no lost result or contradiction. The revision makes strict descent explicit in the definition of a natural rank. It distinguishes the upper-half formula from the lower gap and explains the order of the two counts and the stack suffix in Claim 6.4.

A second AI reader compared the manuscript with the Lean definitions, statements and dependencies. The checks covered full paths, sweep counts, the lower gap, compression, the finite test and closure. The reader found no stronger theorem in the revision. Section 8 now clarifies two points.

1. `WValue` quantifies over its own typing and degree bound. The [wrapper theorem](../formal/FrontierResearch/Sweep.lean#L311) identifies the same count for any displayed typing.
2. The quadratic bound holds for an [open witness](../formal/FrontierResearch/Spectrum.lean#L400). The [closed witness](../formal/FrontierResearch/Spectrum.lean#L412) can change size and type. The result type is allowed to vary.

The correspondence to the published annotated sweeps and the running time estimate remain ordinary mathematical arguments. The four claims in the compression proof explain the construction. The [formal development](../formal/README.md) uses its own decomposition. These internal checks do not establish priority or constitute external peer review.

## Production checks

The [build command](../paper/README.md) reproduced the 24-page A4 PDF from a fresh extraction of the standalone ZIP using Tectonic 0.17.0 and cached packages. The build log had no missing glyphs, unresolved references, overfull or underfull boxes or other warnings. All pages were rendered and inspected, including the table, proof endings, appendix and bibliography.

All 37 labels and nine bibliography items have PDF destinations. The 24 distinct external links retain the previous targets. Their 17 underlying URLs returned HTTP 200. The 11 declaration links were also checked at the indicated lines of the pinned Lean revision. The [executable examples](../formal/SpectrumExamples.lean) reproduced the lists through length five and returned `[true, false, true]` at length six for 29, 30 and 31.

| File in `paper/` | SHA-256 |
| --- | --- |
| `paper.tex` | `ba885817300b632ab0f8c038002f5f09aaf32b4ebc512490c4d710e83c349401` |
| `paper.pdf` | `263acd5ede18f45fdb54e3a0c25947e2544e32a238c3c6f53d36e26dc3be0f01` |
| `paper-source.zip` | `d15bf43fff8cbdcfe5103fb978bef1611045d99b180a73d5799c33a911e166c2` |

Use the [reproduction guide](../docs/review.md) for a clean check. [Issue 16](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/16) identifies the exact integrated commit, its replay, the public download checks and the GitHub workflow runs.
