# The price of hiding erasure in simply typed lambda terms

[Read the working paper](paper.pdf) or [edit the LaTeX](paper.tex). The [source map](../sources/README.md) lists prior results and search limits. The [proof map](../formal/README.md) separates formal and ordinary results. This AI-assisted working paper has had internal review. External peer review and priority remain open.

Rebuild from the repository root with Tectonic 0.17.0. The bibliography is part of the source. No separate figures, bibliography files or local styles are required. The first run may download TeX packages. With those packages cached, add `--only-cached` for an offline build.

```sh
SOURCE_DATE_EPOCH=1797169262 tectonic --untrusted paper/paper.tex
```

`SOURCE_DATE_EPOCH` fixes the PDF creation time to that of the checked-in copy. TeX package versions can also affect the output. To compare the rebuilt PDF with the committed file, run `git diff --exit-code -- paper/paper.pdf`. Proof replay is a [separate check](../formal/README.md).
