# A unitary perfect number cannot be halved exactly 14 times before becoming odd

The proof applies to every unitary perfect number. It rules out the possibility that its prime factorization contains exactly 14 copies of two. The size of the number and the number of repetitions of each odd prime are unrestricted. [Connection to the original problem](NightDemandRootActual.lean)

The proof explores the possible odd prime powers in increasing order. At each step, distinct primes in the denominator of the remaining fraction require distinct prime powers. This bounds the size and number of the remaining choices. Lean checks every proposed cutoff and verifies that the branches cover all the possibilities. [Denominator bound](NightDemandBounds.lean) · [Proof that a completed search entails the result](NightDemandNodeMeaning.lean)

Lean 4.33.1 checked 168,274 states and 935,606 odd candidates in 2590 modules including the final combination. A second audit compared all recorded source and compiled fingerprints and re-read each module's assumption report. The final theorem OMA.BinaryDemand.no_exponent_14 was checked at 11/29/2026 23:45:13. The combined SHA-256 fingerprint is f67da0fbaa1c45c6d8fba5e4bd06770dad41a8d507daca01202b83de17984d8d.

To reproduce, download this directory, install Python 3 and SymPy, and use the project's pinned Lean 4.33.1 environment with the imported Erdős 1052 parent reduction prepared. Run the following command in that environment. [Project verification instructions](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md) · [Replay program](replay_binary_exponent.py)

    lake env python3 /absolute/path/to/replay_binary_exponent.py --exponent 14 --work /absolute/path/to/empty-directory

The project's earlier prime-power argument through exponent 13 is due to @ChristFollower873461. Wall discusses the earlier computational work of Subbarao. [Project proof through 13](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H2.R3.H1.lean) · [Wall's paper](https://doi.org/10.4153/CMB-1975-021-9)
