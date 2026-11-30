# Counting possible examples using the seven families

For every nonnegative integer $K$, the number of unitary perfect numbers whose repeated prime factors have product at most $K$ is at most **$5+\sqrt K/210$**. The same bound holds if $K$ limits the size of the whole number. The first statement also counts numbers larger than $K$ when their repeated part is small enough. [Checked counting theorems](NightFamilyCounting.lean)

The five known examples account for the constant 5. Each further example has one of seven possible scales $s$, and its repeated part can be written as $s a^2 b^3$ for positive integers $a,b$. There is at most one unitary perfect number per repeated part. Counting all the pairs in all seven families therefore gives an upper bound, including any duplicates between families. [Seven possible scales](SevenFamilies.md) · [Recovery from the repeated part](OneNumber.md)

For a fixed $b$, the number of admissible $a$ is at most $\sqrt{K/s}/b^{3/2}$. An elementary sum bounds the entire family by $3\sqrt{K/s}$. Using the seven scales in this sum gives the factor $1/210$. The proof checks the rounding and all small values of $K$. [Family estimate](NightFamilyGeometry.lean) · [Complete calculation](NightFamilyCounting.lean)

Lean 4.33.1 checked both conclusions using the project's three allowed axioms. Subbarao's earlier work includes a square-root bound for counts ordered by the size of the whole number. The present calculation uses the seven scales above and also counts examples ordered by the size of their repeated parts. [Earlier work and counting background](Counting.md)
