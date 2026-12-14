# TLCA26-Lean-bounds handoff · 14 December 2026

[Issue 17](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/17) ·
`codex/tlca26-lean-simplification-20261214` ·
base `723602359d9a6f4108590307190ea71f9c4023ae`

**Proof tip** `ccb7fec5cb70013a2d23795562a804e3987d7728`.
The Quarter and Five pilot is `d930481a7b6b9e403d083259ff713474e4f6eb00`.
The remaining arithmetic copies were removed at
`682b8a1a1241f9098ac6e8a8b478a36e9f74e030`. The proof tip adds the
stronger interval argument and uses it in four modules.

## Integration and next test

**The proof tip needs the ten new inventory entries.** Issue 17 excludes
shared inventories from this worker's edits. [audit.patch](audit.patch)
supplies both append-only changes for an authorized integrator. SHA-256
`d7bd029f74111ed115931ea5bcb18f1316f7c6104d4da1f0b317eb90ad0c4110`.
The full formal PASS below is for the proof tip **with this patch**.
**FAIL** on the worker branch alone, as confirmed by running
`python3.12 scripts/check_formal.py`. It stops at “public theorem
inventory does not match proof sources” because the old inventory lacks
those ten entries. No checker change or exemption is needed.

Take the pilot, wider reuse, then the proof tip in that order. Include the
patch in the same integration. Leave this handoff directory off main.
The next test is the formal gate on the combined tree against current
main. After fetching the worker and applying the proof commits, run
these commands from the integration checkout root.

```sh
worker=origin/codex/tlca26-lean-simplification-20261214
git show "${worker}:research/work/lean-bounds/audit.patch" | git apply --index --check
git show "${worker}:research/work/lean-bounds/audit.patch" | git apply --index
export LEAN_NUM_THREADS=1
python3.12 scripts/check_formal.py
(cd formal && lake env lean ArithmeticExamples.lean && lake env lean SpectrumExamples.lean)
```

## Proof and limits

Write P for zero-budget cost plus one. In `ArithmeticBounds`, `trace_cap`
uses only `Tr.Good` and the old envelope at zero. `cap` supplies that
invariant from `Eval.good`. If each child length is at most m and the sum
at most m+k, `sum_cap` gives P₁+P₂ ≤ 2^m+2^k. When one length is m the
other is at most k. Otherwise both powers are at most half of 2^m.
Identity traces of lengths m and k attain equality for k ≤ m.

At length m+2, `Bounds.Split` describes a neutral split with both lengths
positive, or an erased cut. A zero-length neutral side passes the other
child through unchanged. If one length is m+1, `split_cases` gives an
increment. Otherwise a neutral split loses one shifted unit (k=2), so
P ≤ 2^m+3. Erasure spends a length unit (k=1), so P ≤ 2^m+2. Quarter now
uses `Shape.small` for the whole short case. The prior looser estimate
also considered 2^m+4. In the first proof attempt the final power-sum
step did not close directly with omega. The explicit intermediate bound
2^i+2^j ≤ 2^m makes the slack term unnecessary there.

For actual child evaluations, `split_above` in `ArithmeticBand.lean`
combines that dichotomy with `Upper.band`.
Above 2^m+1 it forces P = 2^m+2^i+1 for i ≤ m. At length m+3,
`split_band` leaves only 3·2^m+1 in (3·2^m, 4·2^m]. At length m+5,
`split_gap` excludes (12·2^m+1, 16·2^m] for these two forms. Half and Seven
each use that exclusion twice. Five uses `split_above` and power spacing
without the old small-length side condition on its split cases.
Used cuts retain their occurrence hypotheses and separate proofs.
There is no new exclusion for unrestricted terms or decision at (10,178).

## Checks

* **PASS** clean formal snapshots of the base and patched proof tip on
  arm64 macOS, Lean 4.33.1 (819816b), Python 3.12.4, one Lean worker,
  zero packages. Timed the calls of the unchanged `scripts/check_formal.py`
  with a monotonic clock, starting in each case without `formal/.lake`.
  The build is `lake build`. Replay sums the individual
  `lake env leanchecker MODULE` wall times in sorted order including the
  root. Exclude the per-module Lake checks and the axiom query from both.
* **PASS** all 90 pre-existing public arithmetic declaration headers or
  definitions match. For all 318 old audited theorems the output of
  `#check @NAME` with `pp.all` and `pp.universes`, and the axiom reports,
  matched the baseline byte for byte. New `pow` and `spacing` use no axioms,
  `pow_sum` uses propext and Quot.sound, the remaining seven also use
  Classical.choice. No previous allowance changed.
* **PASS** fresh checkout of the proof tip, `python3.12 scripts/reproduce.py`
  with fresh external output, all 158 source hashes matched, 36 tests
  and E001–E003. Formal checking ran separately as above. Local receipt
  SHA-256 `9fc553e7d07f9d1533f90b07b369d6d029a7c781bf26931559cb47447ddbf491`.
* **PASS** combined preflight against main
  `3be68d0ff3164c2f70670c28d1299075f2599f19`. The formal tree and checker
  matched the tested snapshot byte for byte. All 38 infrastructure tests
  passed. The new warning lists the two standalone example files. Both
  passed separately, as did the two checks below from the worker root.

```sh
(cd formal && lake env lean ../research/work/lean-bounds/Endpoints.lean)
python3.12 research/work/lean-bounds/check_splits.py
```

[Endpoints.lean](Endpoints.lean) checks the equality families and typed
neutral witnesses for every allowed i. It also checks why the strict
lower bound matters and why Good cannot replace Eval in the exclusion.
A good used trace can combine prices 8 and 5 at equal lengths three.
Erasing a zero-length argument then gives P=14 at length five, contrary
to the split exclusion for evaluations. The [bounded check](check_splits.py)
tests 5,844 ordered splits at lengths 2–10 from E003 child rows through
nine. It does not enumerate used cuts or establish any general result.

Two internal AI readbacks covered the arithmetic proof, especially
saturation in Ratios at `682b8a1` and the exact endpoint and evaluation
conditions at `ccb7fec`. Neither identified a proof defect. The second
review supplied the Good counterexample now checked in Lean. External
review and integration are pending.

## Costs

| Measure | Base | With patch |
| --- | ---: | ---: |
| Arithmetic library lines, including all helpers | 4,626 | 4,473 |
| Arithmetic source bytes | 184,830 | 178,425 |
| Full library modules / direct import edges | 49 / 70 | 50 / 72 |
| Audited public theorems | 318 | 328 |
| Clean build, seconds | 50.68 | 87.24 |
| Whole kernel replay, seconds | 124.61 | 247.34 |

The library saves 153 lines. Including both audit files (+91 lines) the
integration saves 62 lines and 3,767 bytes. The separate handoff includes
68 Lean test lines and 27 Python test lines. The two new import edges are
ArithmeticStep → ArithmeticBounds → Extrema. The graph is acyclic. The
Five and Quarter closures including themselves grow from 35 and 41 to
36 and 42 modules. All modules are reachable from the root.

The clean runs were sequential on a shared machine. Replay of the unchanged
non-arithmetic modules excluding the root also rose from 42.44 to 81.69
seconds. The full runs show a wall-time regression. They cannot isolate its cause.

To separate the cost of the main changed proofs from machine load,
I ran two interleaved passes on the already built import trees. For each
module, run `lake env lean FrontierResearch/ArithmeticNAME.lean` then
`lake env leanchecker FrontierResearch.ArithmeticNAME`. Use Bounds
(candidate only), Band, Five, Half, Quarter, Seven and Below, then the
unchanged Test as a separate control. Alternate which revision goes first
by module, reversing the order on the second pass. Mean totals in seconds
include process startup. CPU time sums user and system child times.

| Targeted check | Base wall / CPU | Revised wall / CPU |
| --- | ---: | ---: |
| Source elaboration including the new helper | 20.42 / 26.38 | 19.77 / 25.17 |
| Kernel replay including the new helper | 32.61 / 19.70 | 35.17 / 20.77 |
| Control elaboration | 1.80 / 2.15 | 1.82 / 2.11 |
| Control replay | 2.48 / 1.85 | 2.60 / 1.81 |

The smaller comparison also shows extra replay time. Two passes do not
establish a speedup or a stable performance penalty. The demonstrated
gain is shared proof structure and less source for the same interfaces.
