# A sixth unitary perfect number would need repeated prime powers multiplying to more than 200 million

This bound applies however large the original number is. Factor a unitary perfect number and multiply only those prime powers whose primes occur at least twice, keeping the full powers. If the product is at most **200,000,000**, the number is one of the five classical examples.

The check covered **29,860 distinct products** represented by 35,515 square-times-cube pairs. Only five products succeeded: 1, 4, 9, 64 and 163,840,000. The last one recovers Wall's 24-digit example. A separate integer calculation found the same five results. [Exact reconstructions](OneNumber.md) · [Wall's paper](https://doi.org/10.4153/CMB-1975-021-9)

The full Lean 4.33.1 run finished on November 30, 2026 at 00:58 UTC. It checked 488 arithmetic modules, the proof joining their intervals, and the final theorem `OMA.PerfectRecovery.classify200000000`. The final theorem used only `propext`, `Classical.choice`, and `Quot.sound`.

To regenerate the arithmetic modules and final theorem from this directory, use the same pinned project environment as for the million bound and run:

```sh
lake env python3 /absolute/path/to/replay_profile_range.py \
  --limit 200000000 --work /absolute/path/to/fresh-directory
```

The generator verifies potential contradictions with integer arithmetic. The formal checker validates the proposed prime factors, the forbidden repetitions, and coverage of every possible product in the range. [Earlier million bound and setup](Million.md) · [Formal connection to the original problem](NightProfileConclusion.lean) · [Replay](replay_profile_range.py)
