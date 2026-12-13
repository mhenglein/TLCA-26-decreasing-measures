# Reproducing the wrapper-count spectrum

Start with the [working paper](../paper/paper.pdf), [proof map](../formal/README.md) and [independent reading record](../reviews/academic.md). Theorems 6A–6C give the lower gap, quadratic witness bound and complete test. [Spectrum.lean](../formal/FrontierResearch/Spectrum.lean) ends with the four direct statements. See [the sweep correspondence](../notes/sweep-map.md) for the translation of the published measure.

## Current manuscript

[Read the PDF](../paper/paper.pdf), [edit the source](../paper/paper.tex) or [download the standalone LaTeX package](https://github.com/mhenglein/TLCA-26-decreasing-measures/raw/main/paper/paper-source.zip). The [publication check](../reviews/typesetting.md) records the comparison with the previous article. [Issue 16](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/16) pins the integrated commit and the public readback. The [complete repository archive](https://github.com/mhenglein/TLCA-26-decreasing-measures/archive/refs/heads/main.zip) also includes the verification scripts, Lean proofs and experiments.

## Previous review copy

[Download the previous review archive](https://github.com/mhenglein/TLCA-26-decreasing-measures/archive/88a33193f0d371509919cc5a5f9f684e71e4e117.zip) at commit `88a33193f0d371509919cc5a5f9f684e71e4e117`. The [receipt](../results/spectrum-review.json) lists SHA-256 hashes of the extracted files. The PDF, LaTeX and Lean sources match those on the integrated commit recorded in [issue 15](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/15). The receipt was added after the archive was checked, so it sits outside that archive. The clean clone and downloaded archive both passed the checks documented at that revision. The rebuilt PDF matched byte for byte.

## Environment

Run from the repository root on a machine with Git, Python 3.12.5 and Lean 4.33.1 available on the path. We used Git 2.50.1, Lake 5.0.0-src+819816b from the pinned Lean distribution and Tectonic 0.17.0. The library uses the standard Lean environment without external packages. Python uses only its standard library. No GitHub token is needed. The first TeX build can download packages.

## Check the archive

In the extracted full repository archive use the following commands. The tests use Git for temporary fixtures. They do not need a repository around the extracted files.

```sh
export LEAN_NUM_THREADS=2
python3.12 scripts/check.py --experiments
python3.12 scripts/check_formal.py
(cd formal && lake env lean SpectrumExamples.lean)
```

The expected results are 36 tooling tests, a pass for [E001](../experiments/records/E001.md) and [E002](../experiments/records/E002.md), and a formal pass with 245 audited declarations and 31 replayed library modules. Each experiment has a 120-second limit. Check the final status of each part. Failure or timeout does not exclude a wrapper count. See the [full verification protocol](reproduction.md) for the distinction between per-run results and claims.

[The example file](../formal/SpectrumExamples.lean) prints the main propositions and checks the lists through five, the three queries at length six and the bounded generator at size one. Its last line should be `[true, false, true]`. This file is a separate executable check, outside the library theorem count. The [independent witness examples](../notes/spectrum.md) use full β graphs and typed sweeps.

## Rebuild the reading copy

From the current repository root use `python3.12 scripts/build_paper.py --check`. It builds from a fresh extraction of the source package, checks for TeX warnings and compares the PDF and ZIP bytes. Add `--offline` to use cached packages only. Omit `--check` to regenerate both published files.

The [standalone package](../paper/paper-source.zip) needs only Tectonic. Extract it in an empty directory and run the command in `BUILD.txt`. To compare the PDF with the checked-in copy directly from a full source tree, use the following commands.

```sh
pdf_copy="$(mktemp)"
cp paper/paper.pdf "$pdf_copy"
SOURCE_DATE_EPOCH=1797173445 RAYON_NUM_THREADS=1 tectonic --untrusted paper/paper.tex
cmp "$pdf_copy" paper/paper.pdf
```

For an offline build add `--only-cached` after the packages are cached. The [source](../paper/paper.tex) includes the bibliography and needs no local figures or style files. Byte equality is sensitive to the TeX package bundle. An unequal byte hash is a reason to compare the rendered pages and references separately.

## Record a fresh-clone receipt

In a clean Git checkout, run this instead of the first two archive commands. The script clones the current commit into a temporary directory. It writes evidence outside the checkout.

```sh
output_root="$(mktemp -d)"
LEAN_NUM_THREADS=2 python3.12 scripts/reproduce.py --formal --output "$output_root/verification"
cat "$output_root/verification/formal.log"
```

Check the revision and source hashes in `receipt.json`. The receipt must show `PASS` for infrastructure, research experiments, formal replay and overall status. To run the example file in the original checkout, first build there with `(cd formal && LEAN_NUM_THREADS=2 lake build)`. The proof audit compares exact reported transitive axioms against [the inventory](../formal/audit.json), then checks the library modules with Lean's kernel replay tool. These checks do not validate priority, the paper's complexity estimates or the translation from the published notation.

## Cost and scope

The upper formula and explicit witnesses often settle small inputs. The general test lists all types up to height $b=9w^2+18w+1$. With one atom the number of types satisfies $d_0=1$ and $d_{i+1}=1+d_i^2$. At height 6 this already exceeds 200 billion. Avoid interpreting an incomplete enumeration as a negative result. The complete theorem is a proof for all inputs, including those too large to run in practice.
