"""Compare independent upper and lower arithmetic sets, old decisions and term semantics."""
import argparse
import json
from pathlib import Path
import sys

from bounds import upper
from fifteen import extended
from projection import upper_tail
from lower import contexts, lower, replay
from query import query

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "experiments"))
from arithmetic import quick


def require(condition, *details):
    if not condition:
        raise AssertionError(details)


def check(limit=12):
    old = json.loads((ROOT / "results/E003.json").read_text())["complete_W"]
    tables = contexts(min(limit, 14))
    if limit == 15:
        constructed = extended(tables)
        bounded = []
        for n, row in enumerate(constructed):
            # Below start every price inside the envelope has a construction.
            start = next(p for p in range(n+1, n+len(row)+2) if p not in row)
            possible = set(range(n+1, start))
            if start <= 1 << n:
                possible.update(upper_tail(bounded, start))
            # Only an exact preceding row may support the next computation.
            require(possible == set(row), "projection", n, possible ^ set(row))
            print(f"projected n={n} first_missing_P={start} exact={len(row)}", flush=True)
            bounded.append(possible)
    else:
        constructed = lower(tables)
        bounded = upper(limit)
    require(len(constructed) == len(bounded) == limit+1, "table length")
    for n, (row, possible) in enumerate(zip(constructed, bounded)):
        yes = set(row)
        require(yes <= possible, n, yes - possible)
        missing = sorted(possible - yes)
        require(not missing, n, missing)
        if n < len(old):
            require({w+1 for w in old[n]} == possible == yes, "E003", n)
        for w in range((1 << n)+1):
            answer = w+1 in yes
            require(query(n, w) == answer, "filter", n, w)
            prior = quick(n, w)
            if prior is not None:
                require(((w+1 in yes) == prior == (w+1 in possible)), "C016", n, w)
        if n >= 5:
            unit = 1 << (n-5)
            require(15*unit in yes and 16*unit in yes, "C013 endpoints", n)
            require(not any(15*unit < p < 16*unit for p in possible), "C013 gap", n)
        if n >= 6:
            require((29 << (n-6)) not in possible, "scaled gap", n)
        print(f"n={n} yes={len(row)} upper={len(possible)} deferred_P={missing}", flush=True)
    require(quick(10, 178) is None and 179 in constructed[10], "first deferral")
    require(191 not in bounded[10], "first new length-ten gap")
    if limit >= 13:
        require(941 not in bounded[13] and {863, 943} <= constructed[13].keys(), "row 13")
        require(all((252, i) in tables[13] for i in range(252)), "radix 252")
    if limit == 15:
        require(len(bounded[15]) == 5031 and 2783 not in bounded[15], "row 15")
        require({2855, 3057, 3311, 3621, 3665} <= bounded[15], "activated scalars")
        require(not ({2983, 3309, 3569} & bounded[15]), "synchronization")
    require(all((42, i) in tables[9] for i in range(42)), "radix 42")
    count, largest = replay(tables, constructed)
    print(f"PASS {count} closed witnesses, largest beta graph {largest} states")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, choices=(12, 13, 14, 15), default=12)
    check(parser.parse_args().limit)
