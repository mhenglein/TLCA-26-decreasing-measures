"""Fast three-way arithmetic test. Inputs are (longest length, original W)."""
import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "experiments"))
from arithmetic import quick

# Bit i records a proved gap at shifted price start+i below 59/256.
# certify.py rebuilds these from lower.py. verify.py --limit 15 checks both bounds.
GAPS = {
    10: (191, 0x144101400001),
    11: (311, 0x1dd4c41d141994141000001d45101005000000141),
    12: (559, int("1fdfddd7d5c41edd5d941f5f59d41d941d50141400001bddd5dd0d101c501599"
                  "110015000000199019001010000005001", 16)),
    13: (941, int("7fff7fff7f7f77ff777f57107fdf7f777b7d76507ff77ff77d7b67507f7c7750"
                  "7e76754077507750505000007dff7f7f777f6f745f7534407f577140777d7d74"
                  "756454007774404054400000797d64507c705040344064005040000057701400"
                  "744040004040000000000000040000000000000000401", 16)),
    14: (1511, int("1fffffffdfffffffdfffdfffdfdfffffdfdfdfffdddfd5c41ffffdffdfffdfdf"
                  "dff7dffddedf5d941fffffdfdfffffdfdffddff7df5fd9d41ffedffd5fdf9dd4"
                  "1fff5fdf5f9ddd501fdf9dd41fdfddd41dd41dd4141400001ffdffffdfffdfff"
                  "dfdfdfffdf7fdfdd1dffdbddd7dd4d101fffdddfdfd5dc501fdbdffddffddfdd"
                  "1fdd9f591dd955001fdf9f9d1d511d501cdd1910151000001ff5dfeddf5d5994"
                  "1ffd5ed51d941d10179d4d101f5d14101d941900141000001dcfdfd015d90500"
                  "1fdc1d10191010000d101d101510000015100000000000001019450001100410"
                  "010000000000000015441c140194050000100100000000000000000000000000"
                  "0000100000000000000000000000000000000000000000000000001", 16)),
    15: (2783, int("1fffffffffffffffdfffffffffffffffdfffffffdfffffffdfffdfffffffffff"
                  "dfffdfffdfffffffdfdfdfffdddfd5c41fffffffffdfffffdfffffffdfffdfff"
                  "dffffdffdfffffdfdff7dffddedf5d941fffffffffffdfffdfffffffffffdfff"
                  "dfffffdfdffffdffdffddfffdf5fd9d41ffffff7dfffffdddffedfff5fdf9dd4"
                  "1ffffffddfffdffddfff5fdedf9ddd501fffdfff1fdfddd41fff9fff9fdfddd4"
                  "1fdfddd41fdfddd41dd41dd4141400001fffffdfffffffffdfffffffdfffffff"
                  "dfffdfffdfffffffdffdffffdfffdfdd1fdfffffdf7fdfdfddffdbddd7dd4d10"
                  "1fffffffdfdfdfffdfffdddfdfd5dc501fffdf7fdfffffdfdfffffdfdffbdfdd"
                  "1fffdfdf5ffd9f591fdfdf5dddd955001fffdfff5fff5fdd1fdddd191fdd9d50"
                  "1fd7dfdd1e591d101ddd1910151000001ffffddfdffff7dfdfbddfcddf5f5994"
                  "1fffffdddff6dddd1fdf1d941fdc5c101dfe5fddd79d4d101ffd9fd91d941d10"
                  "1fdf5d941f5d14101d941900141000001fdfd7ffdfffdd551ddfdf1c159d0500"
                  "1fffdfc51fd91d101f5c1d101d10100016dd4d101fdd1d101ddd1d1015100000"
                  "1ddd1d101510000015101000100000000d501f5dd4d94500151d4d5005940d00"
                  "101d45100540041001000000000000001cdd95c41fd45d84145f599411dd0400"
                  "15041d10141c0500001414000000000014014110101404100000000000000000"
                  "1450041414141000040001000000000000000400000000001000000000000000"
                  "0000000000000000000000000000000011000410000009000010011000000000"
                  "00000000000000001000000000000000000000001", 16)),
}


def band(n, p):
    """Precondition 59/256 <= p/2**n < 1/4 (thus n >= 6)."""
    e = p - (15 << (n-6))
    if e <= 0:
        return e == 0 or 256*p == 59 << n or 512*p == 119 << n
    return (e >> ((e & -e).bit_length() - 1)) in (1, 3, 5, 15)


# floor(2783 * 2**(13*r/20)) for r = 0,...,19, checked by integer powers.
LEADS = (2783, 4366, 6852, 10752, 16872, 26476, 41546, 65192, 102298, 160523,
         251888, 395255, 620222, 973232, 1527165, 2396379, 3760323, 5900579,
         9259001, 14528930)


def reach(n):
    """Exclusive certified endpoint in P coordinates for n >= 15."""
    if n < 15:
        raise ValueError("expected length at least fifteen")
    blocks, rest = divmod(n-15, 20)
    return (LEADS[rest] << (13*blocks)) + int(rest != 0)


def direct(n, w):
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
        return p < start or ((mask >> (p-start)) & 1) == 0
    if p < reach(n):
        return True
    return None


def query(n, w):
    """One additional layer of positive tests, with no recursive fallback."""
    answer = direct(n, w)
    if answer is not None:
        return answer
    p = w + 1
    if direct(n-1, w-1) is True:
        return True
    if p % 2 == 0 and direct(n-1, p//2-1) is True:
        return True
    if p % 3 == 0 and direct(n-2, p//3-1) is True:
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
