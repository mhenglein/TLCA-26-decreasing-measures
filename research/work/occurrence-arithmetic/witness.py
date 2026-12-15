"""Check the four closed terms for issue 18 with E001's separate semantics."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from experiments.check import A, L, V, infer_and_annotate, longest, memory_w, tsize

X = V(0)
I = L(X)


def four(t):
    for _ in range(4):
        t = A(I, t)
    return t


def u(t, z):
    # Two additional binders separate the free seed from the erasing body.
    return A(L(A(I, A(L(V(z + 2)), X))), t)


def replay():
    t = A(L(A(I, X)), X)  # in the context z
    inner = u(t, 0)
    residual = four(inner)
    final = A(L(four(u(X, 1))), t)
    for body, expected in [(t, (2, 2)), (inner, (5, 10)),
                           (residual, (9, 175)), (final, (10, 178))]:
        term = L(body)
        typed = infer_and_annotate(term)
        if typed is None:
            raise AssertionError(("typing", term))
        memo = {}
        observed = longest(term, memo), memory_w(typed[0])
        if observed != expected:
            raise AssertionError((expected, observed))
        print(f"L={observed[0]} W={observed[1]} nodes={tsize(term)} states={len(memo)}")


if __name__ == "__main__":
    replay()
