# Five finite Fermat tests for the seven-factor case

Consider a unitary perfect number in which 3 is the only repeated odd prime and occurs exactly seven times. A Lean proof now shows that its halving count is a positive multiple of 1,048,576. It also shows that one of five specific Fermat numbers would have to possess two different prime factors in specified size ranges. These conclusions require no outside numerical search. The full exclusion of this family has two independent computational routes; the last numerical step of either route still needs a complete proof-kernel check. Erdős problem 1052 remains open. [Sharp six-factor proof](https://github.com/epowell40/open-math-agents/blob/4157c2ef37843145b25954521ca7b0541437d080/research/erdos1052-six-unit-bound/SharpSixFactorBound.md) · [Exact theorem for a hypothetical number](DayFinalFiveFermat.lean)

## The checked ranges

For a Fermat number at level t, the first factor must leave remainder two when divided by three and be at most 2 to the power 69. Its lower bound in the table is strict. The second, different factor leaves remainder one and exceeds the second bound shown. Both factors divide the original number. All five rows passed the Lean kernel. The proof used thirty separately checked intervals of 32,768 candidate positions each to strengthen the first factor's lower bounds. [Five formal interval checks](DayFiveKernelTrials.lean) · [Distinct factors](DayActualSevenTrials.lean)

| Level | First factor exceeds | Second factor exceeds |
|---:|---:|---:|
| 20 | 2⁴¹ | 2³⁹ |
| 24 | 2⁴⁵ | 2⁴⁶ |
| 33 | 2⁵⁴ | 2⁶⁴ |
| 34 | 2⁵⁵ | 2⁶⁶ |
| 35 | 2⁵⁶ | 2⁶⁹ |

At level 35, the product of the Fermat number's prime factors larger than 2 to the power 69 must exceed 2 to the power 1,155,488,402. The original hypothetical number must also contain the nine odd primes 5, 7, 11, 13, 19, 23, 31, 137 and 547, together with at least one of 37 and 43. Its halving count avoids nine further explicitly listed odd divisors. [Level 35 calculation](DayActualF35.lean) · [Required primes](DayActualTenSupport.lean) · [Excluded divisors](DaySevenActualMultipliers.lean)

## Independent arithmetic evidence

The published FermatSearch records cover every necessary first-factor interval up to 2 to the power 69 at all five levels. A separate coverage reader found that eighteen reported rectangles suffice and directly checked 189 additional endpoints. The project catalogue had no listed factor at any of the five levels. The record is evidence for the complete exclusion subject to the reported searches and catalogue. The individual researchers and the exact ranges are listed alongside the replay. [Ranges, sources and credits](PublishedRanges.md)

A direct local search also covered the complete intervals for levels 33, 34 and 35. It enumerated 10,021,590,357 progression positions, performed 1,382,198,886 modular divisibility tests after removing composite candidates, and found no factor. The three level counts of modular tests were 789,824,106, 394,913,866 and 197,460,914. At level 24 a direct run through 2 to the power 64 covered 91,625,968,981 progression positions and performed 12,629,124,030 modular tests with zero hits. The implementation checks its arithmetic against a separate routine, including positive controls using the known factors 641 and 2,424,833. Run `python3 replay_trials.py test` for the controls. For example, `python3 replay_trials.py upper 35 0 full` repeats the entire level-35 scan. These full direct scans are ordinary integer computations. [Replay](replay_trials.py) · [Trial code](day_upper_trial.cpp)

A second route constructs possible prime sets from the original unitary equation. Its independent full runs visited 1,047,121 states and examined 96,283,049 rows. They agreed that no set qualifies. The checker proves that a true result from its starting state excludes the entire seven-factor family, now including odd halving counts. This route uses no published Fermat trial records. [Checked implication](DayWholeSevenFinal.lean) · [Full numerical replay and credits](https://github.com/epowell40/open-math-agents/blob/5ac3ed712df8a66ec27ba1abe40342164d5dcbcb/research/erdos1052-reserved-seven-search/FullEvenComputation.md)

The original two product gaps and distinguished Fermat divisor are from @nocluetoday. The earlier balance and parity reductions include work by @aroth01, @ryansolves and @futurum-dev. The Fermat factor and completed-range discoveries belong to the researchers credited by FermatSearch. [Project reduction](https://github.com/lefttosolve2/open-math-agents/pull/50413) · [Earlier parity credits](https://github.com/epowell40/open-math-agents/blob/f954dd33998d436510f55392659b18d4d80faa6f/research/erdos1052-seven-factor-seeds/EvenMillion.md)

## Replaying the proof

The package contains all 3,224 local Lean source files needed by its entry point. Run `python3 unpack_sources.py --out checked` and then `lake env python3 /absolute/path/to/checked/replay_proof.py` in the pinned project environment with its parent reductions prepared. The entry point imports the consequences, five checked trial ranges, and both search implications. The replay script compiles its imports from source in a fresh temporary directory and checks the printed assumptions. [Unpacker](unpack_sources.py) · [Proof entry point](DayFinalFiveFermat.lean)
