"""Verify the finite certificates for the linear-time filter extension."""
from lower import contexts, lower, replay
from fifteen import extended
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


def check_seeds(tables, rows):
    endpoints = [next(p for p in range(n+1, n+len(row)+2) if p not in row)
                 for n, row in enumerate(rows)]
    require(endpoints[14] >= 1511, "length 14")
    require(endpoints[15] == 2783, "length 15 seed")
    for r, a in enumerate(LEADS):
        exact = 4987**20 << (13*r)
        require((a-1)**20 < exact <= a**20, "leading digits", r)
        require((a**20 == exact) == (r == 0), "strictness", r)
    for k in range(1, 14):
        a = next(i for i in range(1, 386) if i**20 >= 1 << (13*k))
        for j in range(20):
            require(a*reach(16+j) >= reach(16+j+k), "period", j, k)
    # Additional sufficient seeds. No affine tables above cost 14.
    partial = lower(tables + [{}]*4)
    extra = [{} for _ in range(20)]
    extra[16][4447] = partial[16][4447]
    for n, prices in ((17, (7423, 7583, 7589)), (18, (11519, 12227, 12239))):
        extra[n] = {p: partial[n][p] for p in prices}
    for k, a, b, p in ((4, 5, 1, 3566), (4, 3, 2, 6195),
                       (4, 5, 1, 3782), (5, 11, 0, 1741)):
        require((a, b) in tables[k], k, a, b)
        extra[19][a*p+b] = ("affine", (k, (a, b), rows[19-k][p]))
    print("sample seed witnesses and largest graph", replay(tables, extra, 16))
    total = 0
    for n in range(16, 29):
        end = reach(n)
        seen = bytearray(end)
        if n == 16:
            for p in partial[n]:
                if p < end:
                    seen[p] = 1
            for k in range(1, 15):
                for a, b in tables[k]:
                    for q in rows[16-k]:
                        if a*q+b < end:
                            seen[a*q+b] = 1
        for p in extra[n] if n <= 19 else ():
            seen[p] = 1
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
    for n in range(16, 2001):
        end = reach(n)
        require(end**20 >= 4987**20 << (13*(n-16)), "coverage", n)
        require(query(n, end-2) is True, n)
        require(direct(n, end-1) is None, "edge", n)
        require(query(n, (29 << (n-6))-1) is False, "scaled gap", n)
    require(all(query(15, w) is True for w in range(15, 2782)), "length 15 prefix")
    require(query(15, 2782) is False, "first length 15 gap")
    require(all(query(16, w) is True for w in range(16, 4986)), "length 16 prefix")
    require(query(16, 4986) is None, "first deferral")
    huge = 1 << 10000
    require(query(huge, huge) is True and query(huge, huge-1) is False, "early guard")


if __name__ == "__main__":
    tables = contexts(14)
    rows = extended(tables)
    check_masks(rows)
    print("residues", check_cover(tables))
    print("seed prices", check_seeds(tables, rows))
    print("band queries", check_band())
    check_edges()
    print("PASS masks, queries and boundaries")
