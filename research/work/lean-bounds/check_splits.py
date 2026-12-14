"""Bounded regression on E003 child rows. No claim about used cuts."""
import itertools
import json
from pathlib import Path

rows = json.loads(Path("results/E003.json").read_text())["complete_W"]
assert len(rows) == 10
for n in range(2, len(rows)+1):
    m = n-2
    prices = set()
    count = 0
    for erased in (0, 1):
        for a in range(1-erased, n):
            b = n-a-erased
            for x, y in itertools.product(rows[a], rows[b]):
                p = x+y+1+erased
                count += 1
                if max(a, b) <= m:
                    assert p <= 2**m+3-erased
                prices.add(p)
    above = {p for p in prices if p > 2**m+1}
    assert above == {2**m+2**i+1 for i in range(m+1)}
    if n >= 3:
        t = 2**(n-3)
        assert {p for p in prices if 3*t < p <= 4*t} == {3*t+1}
        assert 4*t+1 in prices
    print(n, count, sorted(above))
