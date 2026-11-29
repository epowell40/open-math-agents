# When a unitary perfect number must repeat two odd primes

Start with a unitary perfect number and count its factors of 2. Then count how many times that count itself can be divided by 2. Call the second count the level. For instance, a hypothetical number with 96 factors of 2 would have level 5, since 96 is 32 times 3.

At each of levels **25, 27, 30, 36, 38, 39 and 42**, two *different* odd primes must each occur at least twice. This applies to every unitary perfect number at such a level. At each of the nineteen levels below, if exactly one odd prime repeats, that prime must occur an even number of times. Its only possible values are given in the table. The result is a necessary condition and leaves the existence of numbers at these levels open. [Combined theorems](DayFermatRepeatTable.lean)

| Level | Possible values of the sole repeated odd prime |
| ---: | --- |
| [21](DayPathsLevel21.lean) | 4485296422913 |
| [22](DayPathsLevel22.lean) | 64658705994591851009055774868504577 |
| [23](DayPathsLevel23.lean) | 27962027, 167772161 |
| [25](DayPathsLevel25.lean) | At least two different odd primes repeat |
| [26](DayPathsLevel26.lean) | 12810187352747, 76861124116481 |
| [27](DayPathsLevel27.lean) | At least two different odd primes repeat |
| [28](DayPathsLevel28.lean) | 1766730974551267606529 |
| [29](DayPathsLevel29.lean) | 2405286912458753 |
| [30](DayPathsLevel30.lean) | At least two different odd primes repeat |
| [31](DayPathsLevel31.lean) | 3352259691276003929527, 46931635677864055013377 |
| [32](DayPathsLevel32.lean) | 12704513261569, 25409026523137 |
| [36](DayPathsLevel36.lean) | At least two different odd primes repeat |
| [37](DayPathsLevel37.lean) | 701179711390136401921 |
| [38](DayPathsLevel38.lean) | At least two different odd primes repeat |
| [39](DayPathsLevel39.lean) | At least two different odd primes repeat |
| [40](DayPathsLevel40.lean) | 326895348124320718380574179329 |
| [42](DayPathsLevel42.lean) | At least two different odd primes repeat |
| [43](DayPathsLevel43.lean) | 7482850493766970889994241 |
| [48](DayPathsLevel48.lean) | 1204455993476722797657980929, 2408911986953445595315961857 |

## How the proof works

At level 37, a known prime factor of the 37th Fermat number forces 701179711390136401921 to divide the original number. If this prime occurs an odd number of times, its value plus one contributes two further primes, 43069799 and 84706487. Following the first route gives a square of 5 or an interruption by a repeated odd prime. Following the other gives a square of 3 or another interruption. The only candidate common to the two routes is the starting prime, which must occur an even number of times if it is the sole repeated odd prime. At level 25 two routes have no candidate in common. [Level 37](DayPathsLevel37.lean) · [Level 25](DayPathsLevel25.lean) · [General divisor argument](DayFermatPaths.lean)

The starting divisors come from FermatSearch. Its catalogue credits the discoverers beside each factor. Here every divisor is verified by modular arithmetic, every positive primality claim has a checked certificate, and every step from one factor to the next is proved in Lean. The coverage of the catalogue is irrelevant to these conclusions. The project supplies the unitary divisor product identity. @stubbi previously used the first level-37 route in a different family. @mattdorman previously excluded several of the same levels in the narrower seven-factor family, and @nocluetoday also treated level 36 there. The table above allows any repeated odd prime and makes no prior assumption on how many factors of 3 or any other odd prime occur. [FermatSearch factor discoveries](https://www.fermatsearch.org/factors/faclist.php) · [Primality certificates](DayFermatPathPrimes.lean) · [Earlier level-37 route](https://github.com/lefttosolve2/open-math-agents/commit/a65e471f64dd8b248b3d7384629b82e3ea3d61b6) · [Earlier low levels](https://github.com/lefttosolve2/open-math-agents/commit/fc9f8cd0acfd8689cd1c43b55aef26ce1edc1f80) · [Earlier levels 36 and 38](https://github.com/lefttosolve2/open-math-agents/commit/1e1f31fd8862c9498ce9c012eec145a4be45b895)

For replay, use the pinned Left to Solve Lean environment with its project reductions installed. From this directory run the following with the compiled modules on the Lean search path. The final file prints the axiom dependencies of both table statements.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in DayFermatCheck DayFermatPaths DayFermatPathPrimes; do
  lean -o "$module.olean" "$module.lean" || exit 1
done
for file in DayPathsLevel*.lean; do
  lean -o "${file%.lean}.olean" "$file" || exit 1
done
lean DayFermatRepeatTable.lean
```
