"""Enumerate the seven square-times-cube families for a fixed range."""
from math import isqrt

LIMIT = 10**16
SCALES = [2**20, 2**18*5**2, 2**18*5**3, 2**18*109**2,
          2**18*109**3, 2**16*65537**2, 2**16*65537**3]


def intervals(scale, limit=LIMIT):
    quotient = limit // scale
    b = 1
    while b**3 <= quotient:
        yield b, isqrt(quotient // b**3)
        b += 1
