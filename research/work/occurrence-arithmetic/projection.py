"""Demand-driven refinement of bounds.py on a tail of one row.

The input gives the complete shorter rows in shifted prices. Internally the
vectors are unshifted. All arithmetic pruning is justified in fifteen.md.
"""
from functools import cache

from bounds import add, applications, near_edges, substitutions


class Delayed(dict):
    """Fill related tables together the first time any of them is needed."""

    def __init__(self, compute):
        self.compute = compute

    def __missing__(self, d):
        self.compute(d)
        return self[d]


def upper_tail(previous, start):
    n = len(previous)
    if not n:
        return {1} if start <= 1 else set()
    rows = [{p-1 for p in row} for row in previous]

    def splits(k, w, minimum):
        for i in range(minimum, k+1-minimum):
            for v in rows[i]:
                if w-v in rows[k-i]:
                    yield (i, v), (k-i, w-v)

    def forms(d):
        k, w = d
        if not k:
            return [], set()
        heads = [(v, t, False) for v, t in splits(k-1, w-1, 0)]
        # A protected saved occurrence costs at most the residual.
        for u in range((w-1)//2+1):
            r = k-1, w-1-u
            if r[1] in rows[k-1]:
                for i in range(k):
                    if u in rows[i] and (i, u) in occ[r]:
                        heads.append((r, (i, u), True))
        return heads, set(splits(k, w, 1))

    def survives(d, g, t, mark):
        # A protected nonprefix mark inside G must survive in a component
        # of the same decomposition that produces D = G T.
        if mark in prefix[g] or add(g, t) == d:
            return True
        for r, u, used in cuts[d][0]:
            if u == t and mark in occ[r]:
                if (g in pre[r].get(u, ()) if used else g == r):
                    return True
            if mark not in occ[r] and mark not in occ[u]:
                continue
            left = g[0]-1-(0 if used else u[0]), g[1]-1-u[1]
            if (left, t) in app[r] and (not used or u in occ[left]):
                if mark in occ[left] or mark in occ[u]:
                    return True
        return False

    def load(d):
        heads, neutral = forms(d)
        pairs, common = applications(d, heads, neutral, app, occ, pre, prefix, survives)
        app[d] = pairs
        near[d] = near_edges(d, pairs, sync=True)
        cuts[d] = heads, common

    class Pre:
        def __init__(self, d):
            self.d = d

        def get(self, t, default=None):
            return selective(self.d, t)[0] or default

    class Column:
        """Supply one fixed replacement key to the ordinary substitution rule."""

        def __init__(self, t, index):
            self.t, self.index = t, index

        def __getitem__(self, v):
            values = selective(v, self.t)[self.index]
            return {self.t: values} if values else {}

    @cache
    def selective(d, t):
        if t[0] > d[0] or t[1] > d[1] or t not in occ[d]:
            return (), ()
        pairs = app[d]
        heads, common = cuts[d]
        # A nonadditive pair outside common contributes only to key v.
        candidates = [(v, w) for v, w in pairs
                      if v == t or (v, w) in common or add(v, w) == d]
        s, h = substitutions(d, heads, candidates, common, occ,
                             Column(t, 0), Column(t, 1), near, sync=True)
        return s.get(t, ()), h.get(t, ())

    app, occ, prefix, near = [Delayed(load) for _ in range(4)]
    pre = Delayed(lambda d: pre.update({d: Pre(d)}))
    cuts = {}
    possible = set()
    for i in range(n):
        possible.update(a+b+2 for a in rows[i] for b in rows[n-i-1])
        if i:
            possible.update(a+b+1 for a in rows[i] for b in rows[n-i])
    for v in rows[n-1]:
        if 2*(v+1) >= start:
            possible.update(v+u+2 for _, u in occ[n-1, v])
    return {p for p in possible if p >= start}
