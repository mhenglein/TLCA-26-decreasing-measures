"""Fast three-way arithmetic test. Inputs are (longest length, original W)."""
import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "experiments"))
from arithmetic import quick

# Bit i records a proved gap at shifted price start+i below 59/256.
# certify.py rebuilds these from lower.py. verify.py --limit 13 checks both bounds.
GAPS = {
    10: (191, 0x144101400001),
    11: (311, 0x1dd4c41d141994141000001d45101005000000141),
    12: (559, int("1fdfddd7d5c41edd5d941f5f59d41d941d50141400001bddd5dd0d101c501599"
                  "110015000000199019001010000005001", 16)),
    13: (941, int("7fff7fff7f7f77ff777f57107fdf7f777b7d76507ff77ff77d7b67507f7c7750"
                  "7e76754077507750505000007dff7f7f777f6f745f7534407f577140777d7d74"
                  "756454007774404054400000797d64507c705040344064005040000057701400"
                  "744040004040000000000000040000000000000000401", 16)),
}


def band(n, p):
    """Precondition 59/256 <= p/2**n < 1/4 (thus n >= 6)."""
    e = p - (15 << (n-6))
    if e <= 0:
        return e == 0 or 256*p == 59 << n or 512*p == 119 << n
    return (e >> ((e & -e).bit_length() - 1)) in (1, 3, 5, 15)


# floor(1439 * 2**(13*r/20)) for r = 0,...,19, checked by integer powers.
LEADS = (1439, 2258, 3543, 5559, 8724, 13690, 21482, 33709, 52895, 83001,
         130243, 204373, 320696, 503227, 789648, 1239091, 1944342, 3051000,
         4787532, 7512443)


def reach(n):
    """Exclusive certified endpoint in P coordinates for n >= 14."""
    if n < 14:
        raise ValueError("expected length at least fourteen")
    blocks, rest = divmod(n-14, 20)
    return (LEADS[rest] << (13*blocks)) + int(rest != 0)


def query(n, w):
    """True, False or None (deferred). No general syntax search."""
    earlier = quick(n, w)
    if earlier is not None:
        return earlier
    # The previous test has bounded n in terms of the bit length of P.
    p = w+1
    if 256*p >= 59 << n:
        return band(n, p)
    if n in GAPS:
        start, mask = GAPS[n]
        return p < start or not (mask >> (p-start)) & 1
    if p < reach(n):
        return True
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("w", type=int)
    args = parser.parse_args()
    if min(args.n, args.w) < 0:
        parser.error("expected two natural numbers")
    print({True: "YES", False: "NO", None: "UNKNOWN"}[query(args.n, args.w)])
