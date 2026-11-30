# Replaying the finite proof for the seven-copy case of Erdős #1052

The question for this calculation is whether 3 can occur exactly seven times in the prime factorization of a unitary perfect number when every other odd prime occurs at most once. The checker builds a proof that every possible choice eventually gives a contradiction. Its second output is the precise inequality H2 from @nocluetoday's project reduction. The complete calculation has 1,047,121 states, grouped into 7,090 pieces. [Formal conclusions](NightCompleteSeven.lean) · [Project reduction](https://github.com/lefttosolve2/open-math-agents/pull/50413)

## Reproduce the calculation

Use Linux, Python 3.10 or newer, SymPy, GNU coreutils (including `factor`), and the project's pinned Lean 4.33.1 environment. Prepare the published parent reduction imports on `LEAN_PATH`. Download this directory and the earlier source bundle. In the earlier bundle's directory, run `python3 unpack_sources.py --out /absolute/path/to/prior`. The unpacker verifies the source archive's checksum. [Earlier bundle and credits](https://github.com/epowell40/open-math-agents/tree/32297cef91855925aabd1b0084a07bc58b9ec32d/research/erdos1052-five-fermat-tests) · [Project setup](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md)

From the pinned Lake environment, run this command. Use a dedicated work directory with enough space for the earlier proofs, generated source, and compiled output.

```sh
lake env python3 /absolute/path/to/replay_seven_kernel.py \
  --prior-sources /absolute/path/to/prior --work /absolute/path/to/work --jobs 4
```

The initial run generates divisor hints and a partition of the search. Both must match the embedded SHA-256 values. Each state gives a small arithmetic statement that Lean checks, and its proof uses the already checked results for its children. The final step joins the result at the original starting position to the mathematical argument. It checks the reported assumptions for both final theorems. A completed run prints `Verified both the project gap and the exponent-seven exclusion.`

Use `--sample` to test the first four pieces. Use `--prepared` in place of `--prior-sources` when the earlier checked modules are already available on `LEAN_PATH`. Existing hints or an existing partition may be supplied with `--hints` and `--parts`. Reusing the same working directory rechecks the recorded source and output fingerprints before skipping completed modules. The four-piece sample was tested in a fresh working directory with the earlier modules prepared. Full runs require substantially more time and space.

## Where the mathematics enters

The search grows a set of odd prime factors in increasing order. At each stage it proves either that the target ratio is unreachable, or that its children cover every possible next choice. Proposed divisors and bounds must pass exact integer checks. Python proposes the tree and its witnesses. Lean verifies the data against these rules. The proof includes the reductions needed to cover both parities of the exponent of two. [Single-step checker](NightTreeExec.lean) · [Proof that the rules are sound](NightTreeMeaning.lean) · [Connection to both conclusions](NightFinalBridge.lean)

The two inequalities and distinguished Fermat prime come from @nocluetoday. Earlier reductions include work by @aroth01, @ryansolves and @futurum-dev. The earlier computational replay and six-factor bound document the inputs to this argument. [Prior computational replay](https://github.com/epowell40/open-math-agents/blob/5ac3ed712df8a66ec27ba1abe40342164d5dcbcb/research/erdos1052-reserved-seven-search/FullEvenComputation.md) · [Prior six-factor proof](https://github.com/epowell40/open-math-agents/blob/4157c2ef37843145b25954521ca7b0541437d080/research/erdos1052-six-unit-bound/SharpSixFactorBound.md)
