"""Verify the finite certificates for the linear-time filter extension."""
from lower import contexts, lower
from query import GAPS, LEADS, band, direct, query, reach


def require(condition, *details):
    if not condition:
        raise AssertionError(details)


def check_masks(rows):
    for n, (start, mask) in GAPS.items():
        gaps = [p for p in range(n+1, 59 << (n-8)) if p not in rows[n]]
        require(start == min(gaps) and mask == sum(1 << (p-start) for p in gaps), n)
    for n, row in enumerate(rows):
        for w in range((1 << n)+1):
            expected = w+1 in row
            require(query(n, w) == expected, "filter", n, w)


def check_cover(tables):
    # A representative may exceed a. Store the whole b until taking b mod a.
    modulus = 55440
    covered = bytearray(modulus)
    for k in range(1, 14):
        for a, b in tables[k]:
            if a <= 385 and b <= 8192 and modulus % a == 0 and a**20 >= 1 << (13*k):
                covered[b % a::a] = bytes([1]) * (modulus // a)
    require(all(covered), "uncovered residue", covered.find(0))
    return sum(covered)


def fifteen(tables, rows):
    # Omit cost-15 affine seeds. The other constructors at 15 only consult
    # shorter affine tables. Each resulting price is a sufficient witness.
    found = set(lower(tables + [{}])[15])
    for k in range(1, 14):
        for a, b in tables[k]:
            q = (2782-b)//a
            if q > 15-k:
                found.update(a*p+b for p in rows[15-k] if p <= q)
    require(set(range(16, 2783)) <= found, "length 15 seed")
    return 2783


def check_seeds(tables, rows):
    endpoints = [next(p for p in range(n+1, n+len(row)+2) if p not in row)
                 for n, row in enumerate(rows)]
    require(endpoints[14] >= 1511, "length 14")
    endpoints.append(fifteen(tables, rows))
    for r, a in enumerate(LEADS):
        exact = 2783**20 << (13*r)
        require(a**20 <= exact < (a+1)**20, "leading digits", r)
        require((a**20 == exact) == (r == 0), "strictness", r)
    total = 0
    for n in range(16, 28):
        end = reach(n)
        seen = bytearray(end)
        for k in range(1, 14):
            for a, b in tables[k]:
                first = a*(n-k+1)+b
                stop = min(end, a*endpoints[n-k]+b)
                if first < stop:
                    seen[first:stop:a] = bytes([1])*len(range(first, stop, a))
        require(seen.find(0, n+1) == -1, "uncovered seed", n, seen.find(0, n+1))
        endpoints.append(end)
        total += end-n-1
    return total


def check_band():
    products = [{1}]
    calls = 0
    for n in range(1, 19):
        row = {p+1 for p in products[-1]}
        for i in range(1, n):
            row.update(a*b for a in products[i] for b in products[n-i])
        products.append(row)
        if n < 6:
            continue
        m = 1 << n
        for p in range((59*m+255)//256, m//4):
            expected = (256*p == 59*m or p in row)
            require(band(n, p) == query(n, p-1) == expected, "band", n, p)
            calls += 1
    return calls


def check_edges():
    for n in range(15, 2001):
        end = reach(n)
        require((end-1)**20 < 2783**20 << (13*(n-15)), "upper edge", n)
        require(query(n, end-2) is True, n)
        require(direct(n, end-1) is None, "edge", n)
        require(query(n, (29 << (n-6))-1) is False, "scaled gap", n)
    require(all(query(15, w) is True for w in range(15, 2782)), "length 15 prefix")
    require(query(15, 2782) is None, "first deferral")
    huge = 1 << 10000
    require(query(huge, huge) is True and query(huge, huge-1) is False, "early guard")


if __name__ == "__main__":
    tables = contexts(14)
    rows = lower(tables)
    check_masks(rows)
    print("residues", check_cover(tables))
    print("seed prices", check_seeds(tables, rows))
    print("band queries", check_band())
    check_edges()
    print("PASS masks, queries and boundaries")
