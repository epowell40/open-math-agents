# Which published trial ranges cover the five tests?

FermatSearch lists completed trials by an interval of exponents n and odd multipliers k. Each entry represents numbers of the form k times 2 to the power n, plus one. The five target Fermat levels are 20, 24, 33, 34 and 35. For each level t, a prime divisor must have n at least t+2. Under the cap of 2 to the power 69, n is at most 68. Every odd multiplier above one in those ranges lies in at least one of the 18 recorded rectangles below. The separate k=1 endpoint was directly tested at all 189 applicable level/exponent pairs.

The archived pages examined contained 3,210 completed factoring records and 374 factor-catalogue rows. None of the five target levels had a reported factor. This supports the arithmetic exclusion on the assumption that the reported trials were exhaustive and their outcomes recorded. The listed researchers performed those trials. Our contribution is the coverage check and the independent computations in the companion note. [Completed searches](https://www.fermatsearch.org/stats/done.php) · [Factor catalogue](https://www.fermatsearch.org/factors/faclist.php)

| Exponents n | First k | Last k | Researcher |
|---|---:|---:|---|
| 22–23 | 80,000,000,000,000 | 130,000,000,000,000 | Sergey Kuzmin |
| 22–23 | 130,000,000,000,000 | 500,000,000,000,000 | Dmitry Komin |
| 22–24 | 3,000,000,000,000 | 4,000,000,000,000 | Dmitry Finozhenok |
| 22–24 | 4,000,000,000,000 | 10,000,000,000,000 | Sergey Kuzmin |
| 22–24 | 10,000,000,000,000 | 25,000,000,000,000 | Marko Bodschwinna |
| 22–24 | 60,000,000,000,000 | 80,000,000,000,000 | Sergey Kuzmin |
| 22–25 | 2,000,000,000,000 | 3,000,000,000,000 | Harvey Steven |
| 22–25 | 25,000,000,000,000 | 40,000,000,000,000 | Tadashi Taura |
| 22–25 | 40,000,000,000,000 | 60,000,000,000,000 | Sergey Kuzmin |
| 22–31 | 3 | 2,000,000,000,000 | Tadashi Taura |
| 25–25 | 3,000,000,000,000 | 250,000,000,000,000 | Sergey Kuzmin |
| 26–26 | 549,755,809,680 | 17,592,186,044,416 | Firejuggler |
| 27–27 | 2,000,000,000,000 | 3,000,000,000,000 | Phil Moore |
| 27–27 | 3,000,000,000,000 | 5,000,000,000,000 | Ray Ballinger |
| 28–28 | 2,000,000,000,000 | 21,200,000,000,000 | Phil Moore |
| 32–51 | 2,100,000,000 | 146,500,000,000 | Tadashi Taura |
| 32–99 | 3 | 2,100,000,000 | Andriy Sen |
| 35–35 | 1,000,000,000 | 9,000,000,000,000,000 | Alexander Kruppa |

To reproduce, save the completed-ranges and factor-catalogue pages locally, then run `python3 day_verify_fermat_coverage.py completed.html factors.html`. The script parses both tables, verifies a known factor as a control and checks each endpoint. An updated catalogue can change the result. [Coverage script](day_verify_fermat_coverage.py)

The raw pages used in the November 29 check had the following SHA-256 digests.

- done page, `0b7093da37fbb3ebf478ca6a1decb50e638b30b03aa0fca48f20f290dbb47884`
- factors page, `177791d526bbcafd9ac78973e1f98410265c98fa28cd49501cf306f4043a5702`
