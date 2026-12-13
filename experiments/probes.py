#!/usr/bin/env python3
"""E002. Try to break selection by reducing under binders and in every argument."""
from itertools import product
import json
from pathlib import Path

from check import A, L, V, beta_steps, infer_and_annotate, longest, tsize

BASELINE = Path(__file__).resolve().parents[1] / "results" / "E002.json"
I = L(V(0))
D = L(L(A(V(1), A(V(1), V(0)))))
COLD = L(I)


def apps(t, *tail):
    for v in tail:
        t = A(t, v)
    return t


def projection(m, j):
    t = V(m - 1 - j)
    for _ in range(m):
        t = L(t)
    return t


def vector(bits):
    return L(apps(V(0), *(projection(2, j) for j in bits)))


def run():
    memo = {}
    checked = 0
    records = []
    for h in (0, 1):
        hot = L(apps(V(0), *([D]*h), I, I))
        activation = longest(A(hot, D), memo)
        if activation < (2, 4)[h] or longest(A(COLD, D), memo) != 1:
            raise AssertionError("activation failed")
        for m in range(1, 5):
            profiles = set()
            for bits in product((0, 1), repeat=m):
                v = vector(bits)
                if tsize(v) != 4*m+2 or beta_steps(v):
                    raise AssertionError("vector size or normality")
                profile = []
                for j in range(m):
                    selector = projection(m, j)
                    for choice in (0, 1):
                        left, right = (hot, COLD) if choice == 0 else (COLD, hot)
                        if any(beta_steps(x) for x in (selector, left, right, D)):
                            raise AssertionError("non-normal test argument")
                        probe = apps(v, selector, left, right, D)
                        if infer_and_annotate(probe) is None:
                            raise AssertionError("untypable test")
                        n = longest(probe, memo)
                        expected = m + 3 + (activation if bits[j] == choice else 1)
                        if n != expected:
                            raise AssertionError((bits, j, h, choice, n, expected))
                        package = A(L(apps(V(0), selector, left, right, D)), v)
                        if beta_steps(package) != (probe,) or tsize(package) != tsize(probe)+3:
                            raise AssertionError("sole initial redex or package size")
                        if longest(package, memo) != n+1 or infer_and_annotate(package) is None:
                            raise AssertionError("one-redex length or typing")
                        profile.append(n)
                        checked += 1
                profiles.add(tuple(profile))
            for p in profiles:
                for q in profiles:
                    if p != q and all(a <= b for a, b in zip(p, q)):
                        raise AssertionError(("comparable", p, q))
            if len(profiles) != 2**m:
                raise AssertionError("coincident profiles")
            records.append({"bits": m, "height": h, "cold_length": m+4,
                            "hot_length": m+3+activation, "width": len(profiles)})
    return {"status": "PASS", "summary": "All closed selector probes have the predicted full beta lengths",
            "cases": checked, "single_redex_packages": checked, "distinct_beta_states": len(memo), "profiles": records}


if __name__ == "__main__":
    actual = run()
    if actual != json.loads(BASELINE.read_text()):
        raise AssertionError(("changed baseline", actual))
    print(json.dumps(actual, sort_keys=True))
