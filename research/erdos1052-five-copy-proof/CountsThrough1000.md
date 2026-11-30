# Ten possible counts through 1,000

Suppose a unitary perfect number differs from 90 and its only repeated odd prime factor is 3. If it contains at most 1,000 copies of 3, the count belongs to **11, 13, 19, 764, 811, 827, 877, 914, 953 or 983**. Whether any of these counts occurs remains open here. [Checked conclusion](NightKiloResult.lean)

The earlier result through 800 combined our five- and seven-copy exclusions with project contributions by @adammcarter, @Salofe and others. In the next 200 counts, three earlier project tests already eliminate 147. The new certificates eliminate 47 of the remaining 53. Each certificate also eliminates every odd multiple of its count, however large. [Previous result and credits](https://github.com/epowell40/open-math-agents/blob/7a3944e6b1107fbb7f88d51a00a55bfdaf13135f/research/erdos1052-five-copy-proof/FourCounts.md) · [47 certificates](NightKiloKills.lean) · [Range check](NightKiloArithmetic.lean)

For example, 182,857 is prime and divides one more than 3 raised to the power 802. The balance equation for a unitary perfect number therefore forces 182,857 to occur as a factor. Adding one to this prime gives 182,858, which is divisible by 13 squared. That forces a repeated 13, contrary to the assumption. The same argument works for 2,406 copies, 4,010 copies and every other odd multiple of 802. Some of the other certificates follow several primes before reaching a contradiction. [Checked example `excludes_802`](NightKiloKills.lean)

FactorDB supplied candidate factors during discovery. The proof checker verifies every divisibility and primality claim it uses, including 82 explicit Lucas certificates. Replaying the files requires no factorization service. [Prime certificates](NightKiloPrimes.lean) · [FactorDB](https://factordb.com/)

## Replay

Complete the previous build through 800 in its pinned Lean 4.33.1 environment. Keep its output and all earlier compiled import directories on `LEAN_PATH`. Set `PACKAGE` to the directory containing the four Lean sources linked above. In an empty build directory run the following commands. The final combined import used about 19 GiB of resident memory during our check. [Earlier build instructions](https://github.com/epowell40/open-math-agents/blob/7a3944e6b1107fbb7f88d51a00a55bfdaf13135f/research/erdos1052-five-copy-proof/FourCounts.md)

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in NightKiloPrimes NightKiloKills NightKiloArithmetic NightKiloResult; do
  cp "$PACKAGE/$m.lean" . || exit 1
  lean -j 1 -M 25500 -o "$m.olean" "$m.lean" || exit 1
done
```

The final declaration is `OMA.KiloCounts.through_thousand`. Its printed assumption report contains `propext`, `Classical.choice` and `Quot.sound`.
