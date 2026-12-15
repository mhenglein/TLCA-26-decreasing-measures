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
        # Give a ground argument of shifted price two to a saved function.
        for ell in range(n-2):
            for s, b in tables[n-3-ell]:
                p = ((2*s + b + 2) << ell) + s + b
                row.setdefault(p, ("ground", (ell, s, b)))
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


def witness(tables, n, recipe):
    rule, key = recipe
    if rule == "seed":
        term = subst_top(template(tables, n, key), Z)
    elif rule == "ground":
        ell, s, b = key
        body = template(tables, n-3-ell, (s, b))
        term = A(L(repeat(I, ell, A(X, A(I, Z)))), L(body))
    else:
        ell, a, b, i, j = key
        inside = repeat(I, i, repeat(V(1), a-i, X))
        body = repeat(I, j, repeat(X, b-j, A(L(inside), Z)))
        residual = repeat(I, ell, A(X, I))
        if rule == "triple":
            residual = A(L(A(I, X)), residual)
        term = A(L(residual), L(body))
    return L(close(term))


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
