# Direct trials for five Fermat factor intervals

In the seven-copy case of Erdős problem 1052, a hypothetical number requires a prime factor of one of five Fermat numbers that leaves remainder two on division by three and is at most 2⁶⁹. The direct local trial found zero such divisors in the following ranges. All positions and modular test counts below are disjoint. [Five checked implications](FiveFermatTests.md)

| Fermat level | All candidate primes through | Progression positions | Modular divisibility tests |
|---:|---:|---:|---:|
| 20 | 2^64 | 1,466,015,503,701 | 202,066,133,840 |
| 24 | 2^66 | 366,503,875,925 | 50,527,248,645 |
| 33 | 2^69 | 5,726,623,061 | 789,824,106 |
| 34 | 2^69 | 2,863,311,531 | 394,913,866 |
| 35 | 2^69 | 1,431,655,765 | 197,460,914 |
| Total | | 1,842,540,969,983 | 253,975,581,371 |


These direct runs reach the upper bound required by the proof at levels 33, 34 and 35. The direct runs at levels 20 and 24 stop at the lower limits shown. Published FermatSearch records cover the remaining intervals in the separate catalogue-based argument. The direct runs use exact integer arithmetic outside Lean. The formal proof, direct computation, and historical coverage are available separately. [Published trial ranges and discoverer credits](PublishedRanges.md)

## Disjoint replay intervals

For level t the candidate at index i is 2^(t+2) times (3i+c), plus one. The offset c is one at even levels and two at odd levels. Each interval includes its first index and excludes its end. The sieve removes candidates divisible by small primes up through 200,003 before the modular power test. The smallest candidate exceeds the sieve limit. The replay checks its modular implementation against separate arithmetic and includes known divisors as positive controls. [Replay script](replay_trials.py) · [64-bit trial](day_lower_trial.cpp) · [Extended trial](day_extended_trial.cpp) · [Upper levels](day_upper_trial.cpp)

Append each row's arguments to `python3 replay_trials.py` to repeat it. The arguments specify the program, level, optional bit limit, first index and exclusive end index.

| Replay arguments | Modular tests | Hits |
|---|---:|---:|
| `lower 20 63 0 366503875925` | 50,516,475,142 | 0 |
| `lower 20 63 366503875925 733007751851` | 50,512,762,386 | 0 |
| `lower 20 64 733007751851 837723144972` | 14,433,002,547 | 0 |
| `lower 20 64 837723144972 942438538093` | 14,433,336,581 | 0 |
| `lower 20 64 942438538093 1047153931215` | 14,433,660,769 | 0 |
| `lower 20 64 1047153931215 1151869324336` | 14,433,843,782 | 0 |
| `lower 20 64 1151869324336 1256584717458` | 14,434,090,544 | 0 |
| `lower 20 64 1256584717458 1361300110579` | 14,434,382,762 | 0 |
| `lower 20 64 1361300110579 1466015503701` | 14,434,579,327 | 0 |
| `lower 24 64 0 91625968981` | 12,629,124,030 | 0 |
| `extended 24 66 91625968981 222000000000` | 17,973,594,657 | 0 |
| `extended 24 66 222000000000 241625968981` | 2,705,947,083 | 0 |
| `extended 24 66 241625968981 340000000000` | 13,564,026,524 | 0 |
| `extended 24 66 340000000000 366503875925` | 3,654,556,351 | 0 |
| `upper 33 0 5726623061` | 789,824,106 | 0 |
| `upper 34 0 2863311531` | 394,913,866 | 0 |
| `upper 35 0 1431655765` | 197,460,914 | 0 |

Some parallel trials overlapped. For each boundary below, the recorded prefix ended after the chosen split. A separate run of the public program covered the short excess interval exactly. Subtracting its count gave the disjoint count above. All of the boundary runs also returned zero hits.

| Level | Excess starts | Excess ends | Original prefix test count | Tests subtracted |
|---:|---:|---:|---:|---:|
| 24 | 222,000,000,000 | 222,018,491,733 | 17,976,142,087 | 2,547,430 |
| 24 | 340,000,000,000 | 340,007,563,605 | 13,565,069,375 | 1,042,851 |


## What the proof checker establishes about the published searches

A new standalone Lean proof verifies all 18 recorded search rectangles together. Every prime divisor of any of the five target Fermat numbers at or below 2^69 must fall inside one of the rectangles. This statement includes primes in every residue class. The proof obtains the odd multiplier from the prime itself, checks all 189 possible multiplier-one endpoints by repeated modular squaring, and verifies the coverage for exponents 22 through 68. The rectangle coordinates are the ones attributed to the named researchers in the [original record and credit table](PublishedRanges.md). [Standalone coverage proof](VerifiedPublishedCoverage.lean)

The companion theorem connects those rectangles to the original unitary-perfect-number question. The negative outcomes of the historical searches are explicit assumptions in one theorem. A second theorem uses the five direct computations above and only needs the historical outcomes for level 20 above 2^64 and level 24 above 2^66. The coverage proofs and both implications passed Lean. The large direct runs and the negative outcomes in the historical catalogue carry their stated computational status. [Checked implications](FermatRangeConclusion.lean)

For a standalone coverage check, use the pinned project environment and run `lake env lean /absolute/path/to/VerifiedPublishedCoverage.lean`. To replay the connection to the main problem, run `python3 unpack_sources.py --out checked`, then copy `VerifiedPublishedCoverage.lean`, `FermatRangeConclusion.lean` and `replay_recorded_proof.py` into the unpacked directory. In the pinned project environment with its parent reductions available, run `lake env python3 /absolute/path/to/checked/replay_recorded_proof.py`. [Replay entry point](replay_recorded_proof.py)
