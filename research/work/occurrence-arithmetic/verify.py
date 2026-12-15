"""Compare independent upper and lower arithmetic sets, old decisions and term semantics."""
import argparse
import json
from pathlib import Path
import sys

from bounds import upper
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
    tables = contexts(limit)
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
    require(all((42, i) in tables[9] for i in range(42)), "radix 42")
    count, largest = replay(tables, constructed)
    print(f"PASS {count} closed witnesses, largest beta graph {largest} states")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, choices=(12, 13, 14), default=12)
    check(parser.parse_args().limit)
