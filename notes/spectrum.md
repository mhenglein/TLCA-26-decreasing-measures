# 13 December 2026. From a finite sample to a complete test

[Issue 12](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/12) · A002 · Q003 · base `c9a7e05` · proof revision `e911d1c`

The target was a decision for every pair of nonnegative integers, including open simply typed terms with arbitrary input size and type height. The [proof](../formal/FrontierResearch/Spectrum.lean) uses a bound on witness size. It also constructs closed witnesses, allowing the result type to vary.

## Two failed shortcuts

- A rule for $P=W+1$ that requires at least $\lfloor\log_2P\rfloor$ plus the number of binary ones minus one steps fails at $P=15$. It asks for six steps. Tripling $P=5$ gives fifteen in five steps.
- Adding all pairs of abstract child prices subject only to the length inequality loses information. At length three such a trace can have a used cut with two length-two children of shifted prices four and three. In syntax a surviving occurrence at equal length forces the prices to coincide. Even a length-only rule augmented by that equality may combine a maximal price eight with a length-two price three, suggesting $P=11$ at length four. [C012](../research/claims/C012.md) excludes it.

The accepted construction first demands the bits needed for the two costs. A full marking alone gives no size bound. The pullback proof counts only the copies carrying demands. It charges a pointer for each such copy and marks one surviving use if needed. This leads to [C013](../research/claims/C013.md) and [C014](../research/claims/C014.md). The local full-marking prototype is superseded for this purpose.

## Lean checks

From the repository root after building the library, run

```sh
cd formal
lake env lean --stdin <<'LEAN'
import FrontierResearch
open FrontierResearch.Spectrum
#eval (List.range 6).map spectrum
#eval [29,30,31].map (test 6)
#eval check 1 0 0
#eval check 1 1 1
LEAN
```

The complete lists through five and the three length-six queries give

```text
[[0],
 [1],
 [2, 3],
 [3, 4, 5, 7],
 [4, 5, 6, 7, 8, 9, 11, 15],
 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 23, 31]]
[true, false, true]
true
false
```

The last two calls test the underlying bounded generator at size one. The first two calls use proved shortcuts. The full length-six list was not computed. Do not treat a resource failure on the general search as a negative answer.

## Independent witness check

From the repository root, use the existing full β graph and memory sweeps in [E001](../experiments/records/E001.md). This code never calls the Lean evaluator or the trace functions. It checks every displayed positive entry of lengths one to five and eight endpoint instances of Theorem 6A. The only free name is F. No random seed is used.

```sh
python3.12 - <<'PY'
from experiments.check import A, L, V, infer_and_annotate, longest, memory_w
I = L(V(0))
z = V("F")
def ids(n, t):
    for _ in range(n):
        t = A(I, t)
    return t

def check(t, n, w):
    annotated, _ = infer_and_annotate(t)
    assert longest(t) == n
    assert memory_w(annotated) == w

rows = {0: {0: z}}
five = A(L(ids(2, V(0))), z)
fifteen = A(L(A(I, V(0))), five)
for n in range(1, 6):
    row = {}
    for w, t in rows[n-1].items():
        row[w+1] = A(L(t), z)
        row[2*w+1] = A(I, t)
    if n == 5:
        row[14] = fifteen
    for w, t in row.items():
        check(t, n, w)
    rows[n] = row
    print(n, sorted(row))
four = A(L(A(I, z)), A(I, z))
for m in range(4):
    check(ids(m, fifteen), 5+m, 15*2**m-1)
    check(ids(m+2, four), 5+m, 16*2**m-1)
PY
```

All assertions passed and the five lists matched. The exclusions follow from the theorems. The independent checks only verify witnesses.

## Next question

Can a recurrence on small arithmetic data avoid enumerating types and source terms? For example, the verified formula below half excludes 30 at length six. The remaining lower values still require a faster general method for practical tabulation.
