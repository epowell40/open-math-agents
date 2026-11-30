# Forty-eight possible counts through 2,000

For a unitary perfect number other than 90 whose only repeated odd prime is 3, the number of copies of 3 belongs to the following list whenever it is at most 2,000. The list gives necessary conditions. Whether any entry occurs remains open in this work. [Final theorem and list](NightDoubleRange.lean)

| Range | Remaining counts |
| --- | --- |
| 1–1,000 | 11, 13, 19, 764, 877, 914, 953, 983 |
| 1,001–1,250 | 1009, 1063, 1094, 1097, 1132, 1153, 1172, 1223, 1244 |
| 1,251–1,500 | 1301, 1306, 1324, 1354, 1366, 1423, 1459, 1466, 1483, 1489 |
| 1,501–1,750 | 1556, 1571, 1597, 1601, 1637, 1646, 1663, 1676, 1718, 1747 |
| 1,751–2,000 | 1756, 1759, 1777, 1795, 1811, 1823, 1858, 1871, 1894, 1901, 1951 |

For the second thousand, the project’s earlier divisibility tables exclude 744 counts. We supply 216 further exclusions, each valid at every odd multiple of its count. This leaves 40 entries in the second thousand in addition to the eight from the previous result. The earlier tables and the balance lemmas used to follow prime factors come from other project contributors. [First thousand and credits](https://github.com/epowell40/open-math-agents/blob/99acad31c12ea538b248eb527c9e90ea513ebe78/research/erdos1052-five-copy-proof/EightCounts.md) · [213 divisor-chain proofs](NightDoubleKills.lean) · [Finite interval check](NightDoubleGrid.lean) · [Three further exclusions](NightDoubleRange.lean)

The 213 shorter divisibility proofs use 291 auxiliary Lucas primality certificates. For counts 1,546, 1,579 and 1,741, the roots of the three prime-factor chains have 737, 753 and 831 decimal digits. PARI/GP generated the corresponding elliptic-curve certificates. Lean checked all 285 steps using the earlier elementary point-count argument. Candidate factors from FactorDB and local computations serve as hints. Every divisibility and primality assumption used in the conclusion is checked in Lean. [Lucas proofs](NightDoublePrimes.lean) · [Compact elliptic-curve data](double_curve_rows.py) · [Terminal primes](DoubleCurveLeaves.lean) · [FactorDB](https://factordb.com/)

## Replay

Complete the eight-count proof in its pinned Lean 4.33.1 environment. Keep the previous build and all its earlier dependencies on `LEAN_PATH`. Set `EARLIER_PACKAGE` to the directory containing its `replay_curve_counts.py`, `PACKAGE` to this package, and `NEW_BUILD` to an empty output directory. Replaying the stored inputs requires Python 3.8 or later and the pinned Lean toolchain. The final combination used about 20 GiB of resident memory in our run. [Replay program](replay_two_thousand.py) · [Earlier setup](https://github.com/epowell40/open-math-agents/blob/99acad31c12ea538b248eb527c9e90ea513ebe78/research/erdos1052-five-copy-proof/EightCounts.md)

```sh
python3 "$PACKAGE/replay_two_thousand.py" --previous "$EARLIER_PACKAGE" --work "$NEW_BUILD"
```

The final declarations `OMA.DoubleCounts.through_two_thousand` and `OMA.DoubleCounts.avoid_three_families` report only `propext`, `Classical.choice` and `Quot.sound`.
