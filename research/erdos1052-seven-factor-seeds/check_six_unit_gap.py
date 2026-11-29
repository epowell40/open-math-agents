"""Exhaust a conservative tree for the six-unit gap using integer arithmetic.

The search keeps every possible prime. A failed Fermat congruence or a
proper divisor is sufficient to discard a composite. A composite passing
all tests merely adds a branch. No list of large primes is assumed.

The six-unit problem was isolated in Left to Solve PR 50413. Write n/d for
the product of (p+1)/p over the fixed prefix, using integer numerator and
denominator. The strict upper endpoint is U = 4374/2188. The lower endpoint
is L = U * 2**e/(2**e+1). We test whether a complete support can be in [L,U).

The ledger implies that a prime above three can divide only one shifted
factor p+1, and only to the first power. Every such divisor belongs to the
support, and 547 is unavailable. For the least missing prime p all prime
divisors of p+1 above three are smaller than p. They must therefore
be among the unused primes of the prefix. This gives the subset loop.

Here is the bound on that least prime. Suppose every missing prime exceeds
K. For each missing p choose one prime divisor above three of p+1 if there is
one. A chosen prime q supplies at most one p, and p >= 2*q-1. The resulting
chains start at an available prefix prime, at a shifted number consuming a
three, or at a Mersenne prime 2**j-1. Along a chain whose first missing
prime is r, the sum of 1/(p+1) is at most 2/(r-1), by the geometric series.
There are at most len(free)+threes chains of the first two kinds. For the
Mersenne starts, successive values of r-1 at least double. Their combined
bound is 4/K. Thus the total sum of 1/(p+1) over missing primes is at most
C/K, where C = 2*(len(free)+threes)+4.

The product of the remaining p/(p+1) is at least one minus this sum.
If the total product reaches L, the sum must therefore be at least
1-(n/d)/L. Choosing K strictly above C/(1-(n/d)/L) forces a missing prime
no larger than K. Conversely, when adding p already reaches U, subsequent
factors cannot restore the strict upper bound. These two inequalities give
the cutoffs used below. Every comparison and update uses exact integers.

Run with Python 3 and no external packages. With exponent 69 the bounded
tree has 5,090,612 prefixes and maximum depth 50.
"""
import argparse
from functools import lru_cache
from math import prod
from time import monotonic


CORE = frozenset((5, 7, 23, 137, 547))
SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61)


@lru_cache(maxsize=400_000)
def possible_prime(q):
    if q < 2:
        return False
    for p in SMALL:
        if q % p == 0:
            return q == p
    return all(pow(a, q - 1, q) == 1 for a in (2, 3, 5))


def subsets(free, cap):
    """Generate each squarefree product of available primes in the range."""
    rows = [(1, 0)]
    for index, prime in enumerate(free):
        rows += [(d * prime, mask | (1 << index)) for d, mask in rows if d * prime <= cap]
    return rows


def verify(exponent, progress=0):
    low_num = 4374 * 2**exponent
    low_den = 2188 * (2**exponent + 1)
    started = monotonic()
    nodes = 0
    deepest = 0

    def walk(previous, free, threes, numerator, denominator, path):
        nonlocal nodes, deepest
        nodes += 1
        deepest = max(deepest, len(path))
        if progress and nodes % progress == 0:
            print(f'Checked {nodes:,} prefixes in {monotonic() - started:.1f} seconds', flush=True)
        difference = 4374 * denominator - 2188 * numerator
        if difference <= 0:
            return
        low_gap = low_num * denominator - low_den * numerator
        if low_gap <= 0:
            support = sorted(CORE.union(path))
            raise ValueError(f'Prefix reaches the requested interval. Check this support: {support}')

        # A missing prime must exceed the point where one factor already
        # reaches the strict upper endpoint. At the other end, the standard
        # path estimate forces a missing prime no larger than ceiling.
        lower = max(previous, 2188 * numerator // difference)
        allowance = 2 * (len(free) + threes) + 4
        ceiling = max(previous, allowance * low_num * denominator // low_gap + 1)
        if lower >= ceiling:
            return
        for d, mask in subsets(free, (ceiling + 1) // 2):
            odd = d
            for used in range(threes + 1):
                start = 2 * odd
                if start <= lower + 1:
                    start <<= ((lower + 1) // start).bit_length()
                shifted = start
                while shifted <= ceiling + 1:
                    q = shifted - 1
                    if q not in CORE and possible_prime(q):
                        remaining = tuple(p for j, p in enumerate(free) if not mask & (1 << j))
                        walk(q, remaining + (q,), threes - used,
                             numerator * shifted, denominator * q, path + (q,))
                    shifted *= 2
                odd *= 3

    # 23 is already consumed by 137+1 and 137 by 547+1. The divisor ledger
    # excludes 547 as a supplier. The core has used three factors of three.
    walk(3, (5, 7), 3, prod(p + 1 for p in CORE), prod(CORE), ())
    return nodes, deepest, monotonic() - started


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exponent', type=int, default=69)
    parser.add_argument('--progress', type=int, default=0)
    args = parser.parse_args()
    if args.exponent < 0 or args.progress < 0:
        parser.error('Both arguments must be nonnegative')
    number, depth, seconds = verify(args.exponent, args.progress)
    print(f'Completed exponent {args.exponent} with {number:,} prefixes, '
          f'maximum depth {depth}, and {seconds:.1f} seconds.')
