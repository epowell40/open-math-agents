import NightUniversalCapacity

namespace OMA.BinaryCapacity
open OMA.FermatPaths

/-- If no odd prime occurs twice, the prime exponents alone control the bound. -/
theorem squarefree_odd_large_binary_prime {n b : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (simpleOdd : ∀ q ∈ n.primeFactors, 2 < q → ¬ q^2 ∣ n)
    (room : b * (primeExponents b).card ≤ n.factorization 2) :
    ∃ q ∈ n.primeFactors, q ∣ component n 2 ∧ 2^b < q := by
  apply large_binary_prime perfect
  have empty : repeated n b = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨inside, twice⟩ := Finset.mem_filter.mp hq
    obtain ⟨member, big, _⟩ := Finset.mem_filter.mp inside
    exact simpleOdd q member big twice
  simpa [repeatedBudget, empty] using room

/-- At the cutoff eight, the first four prime factors of 87,360 are 2,3,5,7.
The binary component is 65 and the large prime delivered by the bound is 13. -/
example : 87360 = 2^6 * 3 * 5 * 7 * 13 ∧ 1 + 2^6 = 5 * 13 ∧
    (primeExponents 3).card = 2 ∧ 3 * 2 ≤ 6 ∧ 2^3 < 13 ∧ Nat.Prime 13 := by decide

end OMA.BinaryCapacity
#print axioms OMA.BinaryCapacity.squarefree_odd_large_binary_prime
