# Independent bounded checks

Both programs use Python 3.12 and the standard library. They run deterministically. From the repository root run the following commands.

```sh
python3.12 experiments/check.py
python3.12 experiments/probes.py
```

- [E001](records/E001.md) checks all typable terms with at most ten nodes and at most one free name. It compares full β graphs, a trace evaluator, typed memory sweeps and a structural higher-order interpretation. It also tests full η contraction.
- [E002](records/E002.md) checks comparison probes, including a single initial redex. It calculates actual path maxima, without using the trace or the memory count.

The [manifest](manifest.json) schedules both as acceptance tests with a separate 120-second limit each. Every stored field in the [baselines](../results) is compared. The graph bound is 200,000 memoized states per fresh call in E001 and across the shared E002 memo. A graph cap, exception, mismatch or timeout prevents acceptance. A timeout is inconclusive. No seed, downloads or external datasets are used.

These are independent of the Lean source. Some Python components share term constructors, unification and ordinary capture-avoiding substitution. The memory code has separate shift, substitution and simplification. Agreement cannot exclude a shared misunderstanding of definitions. Neither experiment proves a general theorem.
