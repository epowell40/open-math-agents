# Twelve Fermat levels require two different repeated odd primes

For a unitary perfect number, count its factors of 2, then count the factors of 2 in that count. At levels **25, 27, 30, 31, 32, 36, 37, 38, 39, 42, 43 and 48**, at least two different odd primes must each occur twice or more. This strengthens the earlier seven-level conclusion by adding 31, 32, 37, 43 and 48. [Checked twelve-level theorem](DayTwelveRepeated.lean) · [Earlier path table](RepeatedOddPrimes.md)

At each of the other seven levels in the study, if only one odd prime repeats, its identity is forced. Its exponent must be even. The table gives necessary conditions for hypothetical numbers.

| Level | Sole possible repeated odd prime |
| ---: | ---: |
| 21 | 4485296422913 |
| 22 | 64658705994591851009055774868504577 |
| 23 | 167772161 |
| 26 | 76861124116481 |
| 28 | 1766730974551267606529 |
| 29 | 2405286912458753 |
| 40 | 326895348124320718380574179329 |

For example, the original divisor paths left one possible prime at level 37. That prime leaves remainder 1 on division by 3. A theorem of @adammcarter, extending an argument of S. W. Graham, requires a sufficiently large sole repeated odd prime to leave remainder 2 when the number has more than nine factors of 2. This rules out the last possibility at level 37. At levels 23 and 26, that same project theorem forces the exceptional prime to divide a square plus one. An odd prime leaving remainder 3 on division by 4 cannot do so. [Sparse-prime argument](DaySparseSingleton.lean) · [Earlier project theorem and Graham reference](https://github.com/lefttosolve2/open-math-agents/pull/915)

The path witnesses use factors credited by FermatSearch, and the earlier project uses of these paths are listed in the original note. Every step in both the combined result and the table was checked by Lean. To replay after the earlier table, compile DayRepeatMinimum, DaySparseSingleton and DayTwelveRepeated in that order in the pinned project environment. [Common lower bound](DayRepeatMinimum.lean) · [Exact seven allowed pairs](DayTwelveRepeated.lean) · [FermatSearch factor catalogue](https://www.fermatsearch.org/factors/faclist.php)
