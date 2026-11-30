# Four possibilities below a bound on repeated prime powers

Take any unitary perfect number, with no bound on the number itself. Discard the primes that appear just once and multiply the prime powers that remain. If that product is at most 1,000,000, the original number is **6, 60, 90, or 87,360**. The fifth classical example has repeated prime powers multiplying to 163,840,000. [Exact final theorem](ProfilesMillionFour.lean) · [How a single repeated-prime product identifies the number](OneNumber.md)

Every possible input is a square times a cube: split each exponent of two or more into a nonnegative even part and either zero or three. At this bound there are 2,374 square-times-cube pairs and 2,027 distinct products. For an unsuccessful input, the certificate supplies prime factors that the missing part would have to contain. A contradiction occurs when a required prime is two, already belongs to a fixed prime power, or has already been used. The checker verifies all proposed factorizations and divisions. The four successful inputs are 1, 4, 9 and 64.

Lean 4.33.1 verified 45 arithmetic modules, the combined rows, the full classification and the sharper four-number conclusion. The assumption report for the final conclusion contained only `propext`, `Classical.choice` and `Quot.sound`. A separate exact integer calculation enumerated the distinct products and found the same four numbers.

To replay, download this research directory, prepare the pinned project environment and its imported reductions, and run the following command from the Lake project directory. The work directory must be empty. Python 3 and SymPy generate witnesses; Lean checks each one.

```sh
lake env python3 /absolute/path/to/replay_profile_range.py \
  --limit 1000000 --work /absolute/path/to/fresh-directory
```

The generator, interval checks, correctness argument and replay script are included here. [Generator](make_profile_certificate.py) · [Witness checker](NightProfileExec.lean) · [Proof that the search covers every input](NightProfileConclusion.lean) · [Replay script](replay_profile_range.py)
