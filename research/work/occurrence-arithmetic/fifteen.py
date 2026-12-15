"""Additional sufficient recipes at length fifteen. See fifteen.md."""
from lower import A, I, L, V, X, Z, lower, repeat, subst_top
from experiments.check import shift


def activations():
    # Context hole at index zero, function x at index one.
    def mark(t, count=1):
        return repeat(V(1), count, t)

    def save(t):
        return A(L(shift(t, 1, 1)), X)

    def compose(t, u):
        return subst_top(shift(t, 1, 1), u)

    def power(k):
        return repeat(I, k, X)

    def factor(k):
        return save(mark(power(k)))

    def wrap(t, ell):
        return A(L(repeat(I, ell, A(X, I))), L(subst_top(t, Z)))

    two = power(1)
    triple = save(two)
    five = save(A(I, factor(0)))
    yield 2855, wrap(mark(save(A(I, factor(1))), 3), 5)
    yield 3057, wrap(repeat(I, 3, compose(factor(2), factor(4))), 0)
    yield 3311, wrap(mark(compose(triple, save(mark(power(2), 2)))), 5)
    yield 3621, wrap(mark(five, 4), 5)
    yield 3665, wrap(mark(repeat(I, 4, five), 5), 0)


def extended(tables):
    if len(tables) != 15:
        raise ValueError("expected affine tables of costs zero through fourteen")
    # Omit cost-15 affine seeds. The other rules at 15 use shorter tables.
    rows = lower(tables + [{}])
    row = rows[15]
    for k in range(1, 15):
        for a, b in tables[k]:
            for p, recipe in rows[15-k].items():
                price = a*p+b
                if price not in row:
                    row[price] = ("affine", (k, (a, b), recipe))
    for p, term in activations():
        row[p] = ("explicit", term)
    return rows
