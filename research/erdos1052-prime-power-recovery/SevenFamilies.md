# Seven possible shapes for a new example's repeated part

Every unitary perfect number outside the five known examples must be divisible by **65,536**. The repeated part, formed by keeping every copy of each prime that repeats, must also have one of the seven forms below. Each form is its listed scale multiplied by a positive square and a positive cube. [Checked seven-family theorem](NightFamilyCoverage.lean)

| Number of copies of 2 | Possible scales |
| --- | --- |
| 16 | 65,536 × 65,537² or 65,536 × 65,537³ |
| 18 | 262,144 × 5², 262,144 × 5³, 262,144 × 109², or 262,144 × 109³ |
| 20 or more | 1,048,576 |

To see where the lower bound comes from, the project's classification through thirteen leaves only known cases. The fourteen-copy proof checks 168,274 search states and rules out fourteen copies of 2 at any size. A separate checked proof excludes fifteen copies. This leaves sixteen as the first possible count. [Earlier classification by @ChristFollower873461](https://github.com/lefttosolve2/open-math-agents/blob/87114239b2c3612d15a2d62a0e82ecb70e725756/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H2.R3.H1.lean) · [Fourteen-copy proof](https://github.com/epowell40/open-math-agents/blob/df7408ebbbae360c48be4db1f3f420b10519c697/research/erdos1052-binary-exponent-certificates/Exponent14.md) · [Fifteen- and seventeen-copy proof](NightBinaryResult.lean)

The formulas at sixteen and eighteen follow from the odd primes that must repeat at those counts. At twenty or more, excluding twenty-one allows removal of twenty copies of 2 while leaving the remainder as a square times a cube. The exclusions at seventeen and nineteen cover the gaps between the rows. [Forced factors at sixteen and eighteen](SeedFactors.md) · [Nineteen-copy proof](https://github.com/epowell40/open-math-agents/blob/9b468e53bb85d1173355aee1b3c5ce4ed26c75ca/research/erdos1052-binary-exponents/Nineteen.md) · [Twenty-one-copy proof](https://github.com/epowell40/open-math-agents/blob/c8efcfb8531c47c0be8b199b78496f6dd7ae10ad/research/erdos1052-binary-exponent-certificates/Exponent21.md)

Lean 4.33.1 checked the seven-family conclusion against the original problem and the earlier certificates, with the project's three allowed axioms. This reduction applies at every size. Checking a finite range within these families is a separate calculation. [Binary range in the joined proof](NightQuadFinalBridge.lean) · [Proof for the higher exponents](NightFamilyUpperRange.lean)
