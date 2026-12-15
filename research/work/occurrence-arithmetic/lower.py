"""Sufficient arithmetic tables and an optional independent semantic replay."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from experiments.check import A, L, V, infer_and_annotate, longest, memory_w, subst_top

X, Z = V(0), V("F")
I = L(X)


def contexts(limit):
    """Maps (s, b) at each cost to one derivation for P ↦ sP+b."""
    tables = [{(1, 0): ()}]
    for n in range(1, limit + 1):
        row = {}
        for s, b in tables[-1]:
            row[s + 1, b] = ("save", (s, b))
            row.setdefault((s, b + 1), ("erase", (s, b)))
        for k in range(1, n):
            for s, b in tables[k]:
                for u, c in tables[n-k]:
                    row.setdefault((s*u, s*c+b), ("compose", k, (s, b), (u, c)))
        tables.append(row)
    return tables


def lower(tables):
    scalars = [[a for a,b in table if not b] for table in tables]
    rows = []
    for n, table in enumerate(tables):
        row = {}
        for s, b in table:
            row.setdefault(s+b, ("seed", (s, b)))
        for ell in range(n-2):
            for a in range(n-2-ell):
                b = n-3-ell-a
                residual = (((1 << a) + 1)*(1 << b) + 1) << ell
                for i in range(a+1):
                    for j in range(b+1):
                        saved = ((1 << i) + 1) << j
                        row.setdefault(residual + saved, ("apply", (ell, a, b, i, j)))
        # Tripling instead of repeated doubling outside the application.
        for a in range(n-4):
            b = n-5-a
            residual = 3*(((1 << a) + 1)*(1 << b) + 1)
            for i in range(a+1):
                for j in range(b+1):
                    saved = ((1 << i) + 1) << j
                    row.setdefault(residual + saved, ("triple", (0, a, b, i, j)))
        # A ground argument I^m z given to a saved affine function.
        for ell in range(n-2):
            for m in range(1, n-1-ell):
                for s, b in tables[n-2-ell-m]:
                    p = (((s+1)*(1 << m) + b) << ell) + s + b
                    row.setdefault(p, ("ground", (ell, m, s, b)))
        for k in range(n-3):
            for l in range(n-3-k):
                for d in range(n-3-k-l):
                    rem = n-4-k-l-d
                    for e in range(min(rem, 1)+1):
                        for c in range(rem-e+1):
                            h = rem-e-c
                            for a in scalars[k]:
                                for b in scalars[l]:
                                    saved = (a*(b+e) + b) << h
                                    fresh = b << c
                                    active = (2*a*(fresh+e) + fresh) << h
                                    for g in scalars[d]:
                                        p = saved + g*(active+1)
                                        key = k, l, d, a, b, g, e, c, h
                                        row.setdefault(p, ("marked", key))
        if n:
            for p, child in rows[n-1].items():
                row.setdefault(2*p, ("scale", (2, child)))
        if n >= 2:
            for p, child in rows[n-2].items():
                row.setdefault(3*p, ("scale", (3, child)))
        rows.append(row)
    return rows


def template(tables, n, key):
    """C[X] at depth zero, with the auxiliary seed Z always free."""
    if n == 0:
        return X
    rule, *args = tables[n][key]
    if rule == "compose":
        k, a, b = args
        return subst_top(template(tables, k, a), template(tables, n-k, b))
    inside = template(tables, n-1, args[0])
    return A(L(inside), X) if rule == "save" else A(L(Z), inside)


def close(t, depth=0):
    if t[0] == "v":
        return V(depth) if t == Z else t
    if t[0] == "l":
        return L(close(t[1], depth+1))
    return A(close(t[1], depth), close(t[2], depth))


def repeat(f, count, t):
    for _ in range(count):
        t = A(f, t)
    return t


def open_witness(tables, n, recipe):
    rule, key = recipe
    if rule == "explicit":
        term = key
    elif rule == "affine":
        k, coeff, child = key
        term = subst_top(template(tables, k, coeff), open_witness(tables, n-k, child))
    elif rule == "seed":
        term = subst_top(template(tables, n, key), Z)
    elif rule == "ground":
        ell, m, s, b = key
        body = template(tables, n-2-ell-m, (s, b))
        term = A(L(repeat(I, ell, A(X, repeat(I, m, Z)))), L(body))
    elif rule == "scale":
        factor, child = key
        term = subst_top(template(tables, factor-1, (factor, 0)),
                         open_witness(tables, n-factor+1, child))
    elif rule == "marked":
        k, l, d, a, b, g, e, c, h = key
        y = A(L(Z), X) if e else X
        inner = subst_top(template(tables, k, (a, 0)), A(V(1), y))
        arg = subst_top(template(tables, l, (b, 0)), repeat(X, c, Z))
        body = repeat(I, h, A(L(inner), arg))
        residual = subst_top(template(tables, d, (g, 0)), A(X, I))
        term = A(L(residual), L(body))
    else:
        ell, a, b, i, j = key
        inside = repeat(I, i, repeat(V(1), a-i, X))
        body = repeat(I, j, repeat(X, b-j, A(L(inside), Z)))
        residual = repeat(I, ell, A(X, I))
        if rule == "triple":
            residual = A(L(A(I, X)), residual)
        term = A(L(residual), L(body))
    return term


def witness(tables, n, recipe):
    return L(close(open_witness(tables, n, recipe)))


def replay(tables, rows, start=0):
    checked = largest = 0
    for n in range(start, len(rows)):
        for price, recipe in rows[n].items():
            term = witness(tables, n, recipe)
            typed = infer_and_annotate(term)
            if typed is None:
                raise AssertionError(("typing", n, price))
            memo = {}
            value = longest(term, memo), memory_w(typed[0])
            if value != (n, price-1):
                raise AssertionError((n, price, value))
            largest = max(largest, len(memo))
            checked += 1
    return checked, largest
