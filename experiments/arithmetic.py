#!/usr/bin/env python3
"""E003. Arithmetic decisions and independent typed witness replay."""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from check import A, L, V, Term, infer_and_annotate, longest, memory_w, subst_top

BASELINE = Path(__file__).resolve().parents[1] / "results/E003.json"
MAX_LENGTH = 9
X = V(0)
I = L(X)


def high(n: int, w: int) -> bool | None:
    """The first pass also decides all of the quotient tests."""
    if n < 0 or w < 0:
        raise ValueError("expected nonnegative length and count")
    if w < n:
        return False
    p = w + 1
    if p.bit_length() - 1 <= n // 2:
        return True
    end = 1 if n == 0 else 2 * n
    if n >= 6:
        end = ((43 if n % 2 else 23) << ((n - 6) // 2)) - 1
    if p <= end:
        return True
    if p > 1 << n:
        return False
    for offset, coefficient in [(1, 1), (3, 3), (4, 5)]:
        if n >= offset:
            excess = p - (coefficient << (n - offset))
            if excess > 0:
                # Remove the trailing zeroes, leaving exactly the odd part.
                odd = excess >> ((excess & -excess).bit_length() - 1)
                return odd == 1 or odd == coefficient
    return None


def quarter(m: int, p: int) -> bool:
    """Precondition m >= 2 and 2**m < p <= 2**(m+1)."""
    x = p - (1 << m)
    bits = []
    for _ in range(3):
        j = x.bit_length() - 1
        bits.append(j)
        x -= 1 << j
        if x == 0:
            if len(bits) < 3 or bits[0] + bits[1] == m + bits[2]:
                return True
            break
    for t, divisor in enumerate((3, 5, 9)):
        q, r = divmod(p, divisor)
        if r == 0:
            result = high(m - t, q - 1)
            if result is None:
                raise AssertionError(("unexpected quotient", m, p, t))
            if result:
                return True
    return False


def quick(n: int, w: int) -> bool | None:
    """Mirror Arithmetic.filter?. Unknown sends this implementation to C014."""
    answer = high(n, w)
    if answer is not None:
        return answer
    p = w + 1
    if n == 8:
        end = 70
    else:
        blocks, r = divmod(n - 9, 36)
        end = ((179 if r % 2 else 127) << (r // 2 + 19 * blocks)) - 1
    if p <= end or p == 1 << (n - 2):
        return True
    if p > 1 << (n - 2):
        return quarter(n - 2, p)
    if 256 * p >= 63 << n:
        return 256 * p == 63 << n or 1024 * p == 255 << n
    return None


def compare_products(limit: int) -> int:
    """Independent finite recurrence. Demand equivalence from 63/256 up."""
    rows = [{1}]
    queries = 0
    for n in range(1, limit + 1):
        row = {p + 1 for p in rows[-1]}
        for i in range(1, n):
            row.update(a * b for a in rows[i] for b in rows[n - i])
        rows.append(row)
        for p in range(1, (1 << n) + 2):
            if 256 * p < 63 << n:
                continue
            queries += 1
            if quick(n, p - 1) != (p in row):
                raise AssertionError(("product", n, p))
            if n >= 4 and 1 << (n - 2) < p <= 1 << (n - 1):
                if quarter(n - 2, p) != (p in row):
                    raise AssertionError(("quarter", n, p))
    return queries


def product_rows(limit: int) -> list[dict[int, Term]]:
    """All increment/product prices with one open context per price."""
    rows = [{1: X}]
    for n in range(1, limit + 1):
        row = {p + 1: A(L(b), X) for p, b in rows[-1].items()}
        for i in range(1, n):
            for p, b in rows[i].items():
                for q, a in rows[n - i].items():
                    if p * q not in row:
                        row[p * q] = subst_top(b, a)
        rows.append(row)
    return rows


def affine(t: Term, left: int, right: int) -> Term:
    """(λx. I^left ((λy.z) (I^right x))) t, with z the shared free seed."""
    def ids(k: int, u: Term) -> Term:
        for _ in range(k):
            u = A(I, u)
        return u

    return A(L(ids(left, A(L(V(2)), ids(right, X)))), t)


def next_case(rows: list[list[int]]) -> dict:
    """Necessary splits of the first deferred pair. No test of actual occurrences."""
    shifted = [{w + 1 for w in row} for row in rows]
    for i in range(10):
        if any(179 - p in shifted[9 - i] for p in shifted[i]):
            raise AssertionError(("erasing cut", i))
        if i and any(180 - p in shifted[10 - i] for p in shifted[i]):
            raise AssertionError(("nontrivial neutral split", i))
    counts = {}
    pairs = set()
    for k in range(10):
        candidates = []
        for p in shifted[9]:
            a = 179 - p
            if a not in shifted[k] or p < a:
                continue
            if k == 9 and p != a:
                continue
            if k == 8 and p not in (a + 1, 2 * a):
                continue
            candidates.append((p, a))
        if candidates:
            counts[str(k)] = len(candidates)
            pairs.update(candidates)
    return {"n": 10, "W": 178, "answer": "UNKNOWN", "distinct_price_pairs": len(pairs),
            "necessary_pairs_by_argument_length": counts}


def run() -> dict:
    rows = product_rows(MAX_LENGTH)
    memo: dict[Term, int] = {}

    def verify(n: int, p: int, term: Term) -> None:
        closed = L(term)
        typed = infer_and_annotate(closed)
        if typed is None:
            raise AssertionError(("typing", n, p, closed))
        observed = longest(closed, memo), memory_w(typed[0])
        if observed != (n, p - 1) or quick(*observed) is False:
            raise AssertionError((n, p, observed, closed))

    extras = {
        8: {47: affine(rows[5][15], 1, 0), 59: affine(rows[2][3], 3, 1)},
        9: {107: affine(rows[2][3], 3, 2), 115: affine(rows[2][3], 4, 1)},
    }
    extras[9].update({2 * p: A(I, t) for p, t in extras[8].items()})
    complete = []
    counts = []
    for n, row in enumerate(rows):
        for p, term in row.items():
            verify(n, p, term)
        for p, term in extras.get(n, {}).items():
            if p in row:
                raise AssertionError(("product grammar", n, p))
            verify(n, p, term)
        answers = [quick(n, w) for w in range((1 << n) + 1)]
        yes = [w for w, result in enumerate(answers) if result is True]
        known = set(row) | set(extras.get(n, {}))
        if yes != sorted(p - 1 for p in known):
            raise AssertionError(("positive answers", n, yes))
        unknown = [w for w, result in enumerate(answers) if result is None]
        if unknown:
            raise AssertionError(("unexpected deferral", n, unknown))
        complete.append(yes)
        counts.append([n, len(row), len(unknown)])

    if quick(10, 177) is not True or quick(10, 178) is not None:
        raise AssertionError("unexpected decision below 63/256")
    # Each block of 36 lengths buys 19 bits via twelve ternary digits.
    for n in range(45, 182):
        end = (127 if n % 2 else 179) << ((n - 9) // 2 + (n - 9) // 36)
        if quick(n, end - 2) is not True or quick(n, end - 1) is not None:
            raise AssertionError(("interval boundary", n))
    # On this family the earlier decision procedure must enter its fallback.
    for k in range(257):
        if quick(k + 6, (29 << k) - 1) is not False:
            raise AssertionError(("scaled gap", k))
    return {"complete_W": complete, "length_product_count_deferred": counts,
            "product_witnesses": sum(map(len, rows)),
            "extra_W": {str(n): sorted(p - 1 for p in row) for n, row in extras.items()},
            "product_queries_through_14": compare_products(14),
            "first_deferral": next_case(complete),
            "beta_states": len(memo), "scaled_gap_queries": 257, "interval_edges": 274}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--query", type=int, nargs=2, metavar=("N", "W"))
    args = parser.parse_args()
    if args.query is not None:
        result = quick(*args.query)
        print({True: "YES", False: "NO", None: "UNKNOWN"}[result])
        return
    report = run()
    if report != json.loads(BASELINE.read_text()):
        raise AssertionError(report)
    print(json.dumps({"status": "PASS", "summary":
          f"{report['product_witnesses']} product witnesses and six further witnesses. "
          f"Complete rows 0-9, {report['beta_states']} full beta states."}))


if __name__ == "__main__":
    main()
