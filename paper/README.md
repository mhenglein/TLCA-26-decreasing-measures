# The wrapper-count spectrum of simply typed lambda terms

[Read the PDF](paper.pdf) · [Edit the LaTeX](paper.tex) · [Download the source ZIP](https://github.com/mhenglein/TLCA-26-decreasing-measures/raw/main/paper/paper-source.zip)

The authoritative source is `paper.tex`. It includes the bibliography in the native LaTeX `thebibliography` environment. There are no local figures, style files or separate bibliography dependencies. The project byline identifies the review copy. See the [source map](../sources/README.md) for prior work and the [proof map](../formal/README.md) for the scope of Lean verification.

## Build the standalone article

Unpack the ZIP into an empty directory. With Tectonic 0.17.0 run

```sh
SOURCE_DATE_EPOCH=1797173445 RAYON_NUM_THREADS=1 tectonic --untrusted paper.tex
```

The first run may download TeX packages. Add `--only-cached` for a build using already cached packages. The fixed epoch keeps the PDF timestamp stable. Package versions can also affect the bytes.

## Build and verify the repository files

Run the following commands from the repository root with Python 3.12.5 and Tectonic 0.17.0.

```sh
python3.12 scripts/build_paper.py
python3.12 scripts/build_paper.py --check
```

The [builder](../scripts/build_paper.py) creates a source-only ZIP with build instructions. It compiles a fresh extraction in a temporary directory with one worker and a three-minute limit. It checks the TeX log and prints the two output hashes. The second command leaves the repository untouched. Add `--offline` to either command for cached resources only.

The [publication check](../reviews/typesetting.md) records the manuscript comparison and page review. The [reproduction guide](../docs/review.md) covers formal checks, examples and bounded experiments. Internal AI review is separate from external peer review.
