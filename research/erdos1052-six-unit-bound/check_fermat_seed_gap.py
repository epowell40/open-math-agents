"""Exhaust the seven-factor gap with a reserved prime, using integer arithmetic.

This is the second inequality of Left to Solve reduction 50413, strengthened
from exponent 256 to 69. The argument uses only that some prime in the set
is 2 modulo 3 and 1 modulo 2**21. There is no size bound or Fermat
divisibility test on that prime.

The bound on the smallest missing prime, the increasing-prefix enumeration,
and the conservative primality tests are explained in check_six_unit_gap.py.
Here the core leaves four factors of three. Until a qualifying prime has
appeared, at least one three must be reserved for its successor: this is
exactly what 'can_complete' tests. A prefix reaching the target interval
always stops verification with an error, including a prefix still missing
the reserved prime. Thus an unseeded prefix can never be silently accepted.

Download both Python files into the same directory and run
python check_fermat_seed_gap.py. No third-party packages are needed.
"""
from math import prod
from time import monotonic

from check_six_unit_gap import CORE, possible_prime, subsets


def verify():
    exponent = 69
    low_num = 4374 * 2**exponent
    low_den = 2188 * (2**exponent + 1)
    nodes = 0
    first_seeds = 0
    deepest = 0

    def walk(previous, free, threes, numerator, denominator, path, seen):
        nonlocal nodes, first_seeds, deepest
        nodes += 1
        deepest = max(deepest, len(path))
        difference = 4374 * denominator - 2188 * numerator
        if difference <= 0:
            return
        gap = low_num * denominator - low_den * numerator
        if gap <= 0:
            raise ValueError(f'Prefix enters the target interval: {path}, seed seen: {seen}')

        lower = max(previous, 2188 * numerator // difference)
        allowance = 2 * (len(free) + threes) + 4
        ceiling = max(previous, allowance * low_num * denominator // gap + 1)
        if lower >= ceiling:
            return
        for divisor, mask in subsets(free, (ceiling + 1) // 2):
            odd = divisor
            for used in range(threes + 1):
                shifted = 2 * odd
                if shifted <= lower + 1:
                    shifted <<= ((lower + 1) // shifted).bit_length()
                while shifted <= ceiling + 1:
                    q = shifted - 1
                    qualifies = q % (2**21) == 1 and q % 3 == 2
                    can_complete = seen or qualifies or used < threes
                    if can_complete and q not in CORE and possible_prime(q):
                        first_seeds += int(qualifies and not seen)
                        remaining = tuple(p for j, p in enumerate(free) if not mask & (1 << j))
                        walk(q, remaining + (q,), threes - used,
                             numerator * shifted, denominator * q, path + (q,), seen or qualifies)
                    shifted *= 2
                odd *= 3

    walk(3, (5, 7), 4, prod(p + 1 for p in CORE), prod(CORE), (), False)
    return nodes, deepest, first_seeds


if __name__ == '__main__':
    start = monotonic()
    nodes, depth, seeds = verify()
    print(f'Completed {nodes:,} prefixes, maximum depth {depth}, {seeds} first seed edges,'
          f' in {monotonic() - start:.1f} seconds.')
