# A sixth unitary perfect number would need repeated prime powers multiplying to more than ten billion

Keep every prime that occurs at least twice in the number, with all its copies, and multiply them. If that product is at most ten billion, a unitary perfect number must be one of the five known examples. The bound applies even when the original number is much larger. For instance, the 24-digit fifth example is covered because its repeated prime powers multiply to 163,840,000. [How to recover all five numbers](OneNumber.md)

Every possible repeated-prime product occurs as a square times a cube. There were 255,974 such pairs in this range, representing 214,122 different products. A separate integer calculation and the formal classification both recover only the five known examples. [Counting argument](NightPowerfulRange.lean) · [Formal classification argument](NightProfileConclusion.lean)

Lean 4.33.1 checked 3,098 arithmetic modules, their combination and the final theorem OMA.PerfectRecovery.classify10000000000. A second audit read all 3,100 sources, compiled files and assumption reports. The final theorem was checked at 11/29/2026 22:12:02. The combined SHA-256 fingerprint is aefff9d11a26d166cd149f5fede63e7e7612c7b1233a37e93e85bf44e00c8d87.

To reproduce, download this directory, follow the project's pinned Lean setup in the earlier replay note, and run the following command from the prepared Lake environment. [Setup and earlier classification](Million.md) · [Replay program](replay_ten_billion.py)

    lake env python3 /absolute/path/to/replay_ten_billion.py --work /absolute/path/to/empty-directory
