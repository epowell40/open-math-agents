"""Compare the published seven-factor sieve and two new lists of bases.

Pass ExtendedSevenBases.lean, ExtendedSevenFurther.lean and the earlier
Erdos1052...H2.R1.lean reduction containing sieve_odd and sieve_even.
"""
import ast
from pathlib import Path
import re
import sys


def listed_bases(source):
    batches = re.findall(r"private def batch\d+ : List ℕ := (\[[\d, ]+\])", source)
    if not batches:
        raise ValueError("No batches in input")
    bases = {d for batch in batches for d in ast.literal_eval(batch)}
    if "def allBases : List ℕ := 808::newBases" in source:
        bases.add(808)
    return bases


def odd_multiples(bases, limit):
    return {m for d in bases for m in range(d, limit + 1, 2*d)}


def main(first, further, earlier):
    new = listed_bases(first) | listed_bases(further)
    minimal = set()
    for d in sorted(new):
        if all(d % k or (d // k) % 2 == 0 for k in minimal):
            minimal.add(d)
    old = set()
    for name, expected in [("sieve_odd", 238), ("sieve_even", 249)]:
        statement = re.search(r"\btheorem " + name + r"\b(.*?)\s*:= by", earlier, re.S)
        values = {int(x) for block in re.findall(r"\{([\d\s,]+)\}", statement[1])
                  for x in re.findall(r"\d+", block)}
        if len(values) != expected:
            raise ValueError(f"Unexpected size of {name}")
        old.update(values)
    old.update(set(range(10,258)) - {11,13})
    old.update(2**i for i in range(9,20))
    covered = odd_multiples(minimal, 1500)
    earlier_covered = odd_multiples(old, max(minimal))
    window = set(range(256,1501))
    print(f"{len(new)} listed bases, {len(minimal)} after removing redundant odd multiples")
    print(f"{len(minimal-earlier_covered)} bases outside the earlier progressions")
    print(f"{len((covered-earlier_covered) & window)} additional values from 256 through 1500")
    print(f"Uncovered by these two new lists in that range: {sorted(window-covered)}")


if __name__ == "__main__":
    main(*(Path(p).read_text(encoding="utf-8") for p in sys.argv[1:]))
