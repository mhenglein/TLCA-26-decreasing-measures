"""Necessary arithmetic tables for L and original W. No oracle or term search."""
from collections import defaultdict

ZERO = (0, 0)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def cut(r, u, used):
    return r[0] + 1 + (0 if used else u[0]), r[1] + u[1] + 1


def applications(d, heads, neutral, app, occ, pre, prefix, survives=None):
    """Retain actual head forms when propagating protected subterms."""
    pairs = neutral | {(d, ZERO), (ZERO, d)}
    common = set()
    c = {d, ZERO}
    for v, w in neutral:
        c.update(occ[v], occ[w])
    for r, u, used in heads:
        c.update(occ[u])
        if used:
            for f in pre[r].get(u, ()):
                pairs.add((f, u))
                c.update(occ[f] & occ[r])
        else:
            pairs.add((r, u))
            c.update(occ[r])
        for g, t in app[r]:
            if not used or (u in occ[g] and (survives is None or survives(r, g, t, u))):
                v = cut(g, u, used)
                common.add((v, t))
                if v != d:
                    c.update(occ[t], occ[v] & (occ[g] | occ[u]))
    pairs.update(common)
    left = {d}
    for v, _ in pairs:
        if v != d:
            left.update(prefix[v])
    prefix[d] = left
    occ[d] = c | left
    return pairs, common


def near_edges(d, pairs, sync=False):
    """Group short strict inclusions by side, length difference and sibling."""
    edges = defaultdict(set)
    limit = 8 if sync else 3
    for v, w in pairs:
        for side, child, other in ((0, v, w), (1, w, v)):
            gap = d[0]-child[0]
            if 0 < gap <= limit:
                edges[side, gap, other].add(child)
    return edges


def matches(old, new, x, r, near, occ, sync=False):
    """Can a growing occurrence follow the same applications on both sides?"""
    if old not in occ[x] or new not in occ[r]:
        return False
    if x[0] == old[0]:
        return x == old and r == new
    for key, children in near[x].items():
        if key[1] > x[0]-old[0] or key not in near[r]:
            continue
        for a in children:
            if old not in occ[a]:
                continue
            for b in near[r][key]:
                if not (new[1]-old[1] <= b[1]-a[1] <= r[1]-x[1]):
                    continue
                if sync and key[1] == 1:
                    increment = x[1] == a[1]+1 and r[1] == b[1]+1
                    doubled = x[1] == 2*a[1]+1 and r[1] == 2*b[1]+1
                    if not (increment or doubled):
                        continue
                if matches(old, new, a, b, near, occ, sync):
                    return True
    return False


def substitutions(d, heads, pairs, common, occ, pre, spine, near, sync=False):
    """Group possible source pairs by price pair t of a substituted term."""
    s = defaultdict(set)
    h = defaultdict(set)
    h[d].add(ZERO)  # replacing a bare variable
    h[ZERO].add(d)  # inert head on an arbitrary argument
    for v, w in pairs:
        if d in (v, w):
            continue
        additive = add(v, w) == d
        if not additive and (v, w) not in common:
            # Only the bare head is possible.
            h[v].add(w)
            h[v].update(pre[w].get(v, ()))
            continue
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
                            wide = sync and 8*(x[1]+1) >= 3 << x[0]
                            if (r[0]-x[0] == u[0]-y[0] and (sync or r[0] == x[0]+1)
                                    and r[0] > x[0] and 0 < x[0]-y[0] <= (8 if wide else 3)
                                    and not matches(y, u, x, r, near, occ, sync)):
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
    prefix, near = {}, {}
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
            pairs, common = applications(d, heads[d], neutral[d], app, occ, pre, prefix)
            if n < limit-1:
                app[d] = pairs
                near[d] = near_edges(d, pairs)
                pre[d], spine[d] = substitutions(d, heads[d], pairs, common, occ, pre, spine, near)
    return [{w + 1 for _, w in row} for row in rows]
