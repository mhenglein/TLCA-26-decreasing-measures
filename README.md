# TLCA 26. How simple can a termination measure be?

[Read the working paper (PDF)](paper/paper.pdf) · [Edit the LaTeX](paper/paper.tex) · [Lean proof](formal/FrontierResearch/Spectrum.lean) · [Proof map](formal/README.md)

Gödel's [question, submitted by Henk Barendregt](https://tlca.di.unito.it/opltlca/opltlcasu33.html), asks for a simple rank that falls at every β step. We study how much a rank can overestimate the longest reduction length $L$.

**The full spectrum is decidable.** For every length $n$ and proposed count $w$, our [Lean test](formal/FrontierResearch/Spectrum.lean) decides whether any simply typed term has $L=n$ and $W=w$. Every accepted pair also occurs on a closed term. Here $W$ is [Barenbaum and Sottile's original wrapper count](https://doi.org/10.4230/LIPIcs.FSCD.2023.11). Earlier exact ranks include de Vrijer's and [Sottile's modified measure](https://cristiansottile.ar/sottile_phd-thesis.pdf).

## What is new?

- **Theorem 6A** gives a sharp gap below half the maximum of $W+1$. At length six, 29 and 31 occur as wrapper counts. **30 is impossible**.
- **Theorems 6B and 6C** replace an unbounded search by a finite one. If $(n,w)$ occurs, some open witness has at most $9w^2+18w+1$ syntax nodes. The [full result](research/claims/C014.md) includes both directions and every observation budget.
- For $n\ge 1$, exactly $n$ counts occur in the upper half. They are $2^{n-1}+2^i-1$ for $0\le i<n$. Together with the new results this gives the following complete examples.

| Longest length | All possible wrapper counts |
| ---: | --- |
| 0 | 0 |
| 3 | 3, 4, 5, 7 |
| 4 | 4–9, 11, 15 |
| 5 | 5–17, 19, 23, 31 |

**What remains open?** The general search can be very large. A fast arithmetic classification of the lower half would be useful. The project also leaves open unrestricted comparison of compact ordinal codes and the broader meaning of “simple”. The [research state](STATE.md), [claims](research/INDEX.md) and [priority notes](sources/README.md) distinguish proofs, limits and prior work. This is AI-assisted research with internal review.

## How the measure changes

Four nested identities take four steps and leave fifteen wrappers. At a contraction, the original measure counts an extra copy of the argument even when it survives. Our prices $F_k$ can see whether the binder is used at the first $k$ contractions along each trace path. They skip this extra copy on a visible use.

For the precise observation in the paper, each $F_k$ is the least possible natural rank and strictly decreases at every β step. Its worst value is $\min(k,n)+2^{\max(n-k,0)}-1$. At length $n+k$, the possible $F_k$ values are exactly $k$ plus the possible $W$ values at length $n$. See [the proof of the translation](research/claims/C011.md) and the separate [comparison lower bound](research/claims/C008.md).

## Reproduce

Use Git, Python 3.12, Lean 4.33.1 and Lake in a clean checkout. No additional Python or Lean packages are required.

```sh
output_root="$(mktemp -d)"
python3.12 scripts/reproduce.py --formal --output "$output_root/verification"
```

See the [quick examples](notes/spectrum.md), [experiment commands](experiments/README.md) and [axiom inventory](formal/audit.json). The audit covers 241 public theorems across 31 library modules.

Build the PDF from the repository root with Tectonic 0.17.0. The [source](paper/paper.tex) contains the bibliography. See the [build notes](paper/README.md) for requirements.

```sh
SOURCE_DATE_EPOCH=1797173445 tectonic --untrusted paper/paper.tex
```
