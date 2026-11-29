"""Replay the integer certificates in a SeedPassExtended*.lean file.

Usage: python audit_extended_cases.py SeedPassExtendedWide.lean
Only the Python standard library is required. Lean also checks the general
implications that connect these integer certificates to unitary perfection.
"""

import ast
from functools import lru_cache
from math import isqrt, prod
from pathlib import Path
import re
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def audit(path):
    source = path.read_text(encoding="utf-8")
    published = {}
    pattern = r"(?:LargerPrimes\.)?verifiedPrime (\d+) (\d+) (\[[\d, ]+\])"
    for p, witness, factors in re.findall(pattern, source):
        published[int(p)] = int(witness), ast.literal_eval(factors)

    @lru_cache(None)
    def is_certified_prime(p):
        if p < 10000:
            return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))
        if p not in published:
            return False
        a, factors = published[p]
        return (prod(factors) == p - 1
                and all(is_certified_prime(q) for q in set(factors))
                and pow(a, p - 1, p) == 1
                and all(pow(a, (p - 1) // q, p) != 1 for q in set(factors)))

    bases = set()
    record = r"private theorem oddCase(\d+) [^\n]+\n(.*?)(?=\n\s*\n|\Z)"
    step = r"have z\d+ : (\d+)∈P := h\.(initial|next) (\d+) p\d+ \(by decide\)(?: (\d+) z\d+)?"
    for label, body in re.findall(record, source, re.S):
        d = int(label)
        require(d not in bases, f"duplicate base {d}")
        bases.add(d)
        forced = set()
        seed = (2**d + 1) * 2188
        for number, kind, number_again, supplier in re.findall(step, body):
            p = int(number)
            require(number == number_again and p > 3 and is_certified_prime(p), f"prime at {d}")
            if kind == "initial":
                require(seed % p == 0, f"seed at {d}")
            else:
                parent = int(supplier)
                require(parent in forced and (parent + 1) % p == 0, f"step at {d}")
            require(p not in forced, f"duplicate prime at {d}")
            forced.add(p)
        square = re.search(r"exact h\.square (\d+) ", body)
        if square:
            q = int(square[1])
            require(q > 3 and is_certified_prime(q), f"square prime at {d}")
            obstruction = q*q
        else:
            require("exact h.three S sub" in body, f"missing obstruction at {d}")
            obstruction = 3**8
        require(seed * prod(p + 1 for p in forced) % obstruction == 0, f"budget at {d}")

    if "def allBases : List ℕ := 808::newBases" in source:
        # The Lean file invokes the separately accepted no-13 proof (#60061).
        # These are the finite premises needed to enter that proof.
        seed = (2**808 + 1) * 2188
        forced = set()
        edges = [(257, 0), (547, 0), (203617, 0), (43, 257), (11, 43),
                 (137, 547), (23, 137), (1669, 203617), (167, 1669),
                 (5, 1669), (7, 167)]
        for p, parent in edges:
            require(all(p % d for d in range(2, isqrt(p) + 1)), f"808 prime {p}")
            require(parent == 0 or parent in forced, f"808 predecessor {p}")
            require((parent + 1 if parent else seed) % p == 0, f"808 divisibility {p}")
            forced.add(p)
        require(168 * 14 % 49 == 0, "808 shared seven")
        require({5, 7, 11, 23, 43, 137, 257, 547} <= forced, "808 core")
        bases.add(808)

    listed = set()
    for group in re.findall(r"private def batch\d+ : List ℕ := (\[[\d, ]+\])", source):
        listed.update(ast.literal_eval(group))
    require(listed | ({808} if "def allBases " in source else set()) == bases, "dispatched bases")
    highest = re.search(r"theorem expanded_finite_bound.*?\n\s*(\d+)<padicValNat", source, re.S)
    require(highest, "finite bound")
    top = int(highest[1])
    for m in range(256, top + 1):
        require(any(m % d == 0 and (m // d) % 2 for d in bases), f"finite coverage at {m}")
    print(f"Verified the integer witnesses for {len(bases)} bases and coverage from 256 to {top}.")
    print("The Lean source includes the separate proof covering 0 through 255.")


if __name__ == "__main__":
    audit(Path(sys.argv[1]))
