"""Necessary arithmetic tables for L and original W. No oracle or term search."""
from collections import defaultdict

ZERO = (0, 0)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def cut(r, u, used):
    return r[0] + 1 + (0 if used else u[0]), r[1] + u[1] + 1


def applications(d, heads, neutral, app, occ, pre):
    """Immediate subterms of an application, retaining common head cuts."""
    pairs = neutral | {(d, ZERO), (ZERO, d)}
    common = set()
    for r, u, used in heads:
        if used:
            pairs.update((f, u) for f in pre[r].get(u, ()))
        else:
            pairs.add((r, u))
        for g, t in app[r]:
            if not used or u in occ[g]:
                common.add((cut(g, u, used), t))
    return pairs | common, common


def substitutions(d, heads, pairs, common, occ, pre, spine):
    """Group possible source pairs by price pair t of a substituted term."""
    s = defaultdict(set)
    h = defaultdict(set)
    h[d].add(ZERO)  # replacing a bare variable
    h[ZERO].add(d)  # inert head on an arbitrary argument
    for v, w in pairs:
        if d in (v, w):
            continue
        additive = add(v, w) == d
        for t, xs in spine[v].items():
            for x in xs:
                # A nonempty old prefix under a newly active head has
                # strictly grown and shares a head cut with the whole.
                if not additive and not (x == ZERO and v == t):
                    if x[0] >= v[0] or (v, w) not in common:
                        continue
                h[t].add(add(x, w))
                h[t].update(add(x, y) for y in pre[w].get(t, ()))
        if additive:
            for t, xs in pre[v].items():
                for x in xs:
                    s[t].add(add(x, w))
                    s[t].update(add(x, y) for y in pre[w].get(t, ()))
            for t, ys in pre[w].items():
                s[t].update(add(v, y) for y in ys)
    for t, xs in h.items():
        s[t].update(xs)
    for r, u, used in heads:
        for t, xs in pre[r].items():
            for x in xs:
                if not used or u in occ[x]:
                    s[t].add(cut(x, u, used))
                if used:
                    # The saved argument occurs in the old residual. Its growth
                    # in both coordinates is bounded by the residual's growth.
                    for y in occ[x].intersection(pre[u].get(t, ())):
                        if u[0]-y[0] <= r[0]-x[0] and u[1]-y[1] <= r[1]-x[1]:
                            if (r[0] == x[0]+1 and r[1]+1 == 2*(x[1]+1)
                                    and u[0] > y[0] and u[1]+1 != 2*(y[1]+1)):
                                continue
                            s[t].add(cut(x, y, True))
                else:
                    s[t].update(cut(x, y, False) for y in pre[u].get(t, ()))
        if not used:
            for t, ys in pre[u].items():
                s[t].update(cut(r, y, False) for y in ys)
    return s, h


def upper(limit):
    """Enclose all semantic pairs. Return shifted prices at lengths 0 to limit."""
    rows, app, occ, pre, spine = [], {}, {}, {}, {}
    for n in range(limit + 1):
        heads = defaultdict(list)
        neutral = defaultdict(set)
        for i in range(n):
            for r in rows[i]:
                for u in rows[n-1-i]:
                    heads[cut(r, u, False)].append((r, u, False))
                if i == n-1:
                    for u in occ[r]:
                        heads[cut(r, u, True)].append((r, u, True))
                if i:
                    for u in rows[n-i]:
                        neutral[add(r, u)].add((r, u))
        row = set(heads) | set(neutral) if n else {ZERO}
        rows.append(row)
        if n == limit:
            break
        for d in row:
            pairs, common = applications(d, heads[d], neutral[d], app, occ, pre)
            app[d] = pairs
            c = {d, ZERO}
            for v, w in pairs:
                for child in (v, w):
                    if child != d:
                        c.update(occ[child])
            occ[d] = c
            if n < limit-1:
                pre[d], spine[d] = substitutions(d, heads[d], pairs, common, occ, pre, spine)
    return [{w + 1 for _, w in row} for row in rows]
