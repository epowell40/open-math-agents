import NightBinarySmall
import NightBinaryActual

/-! Classification for several small exponents of two, without a bound on the original number. -/
namespace OMA.BinarySearch

theorem classify_small {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (tested : n.factorization 2≤11 ∨ n.factorization 2=13 ∨ n.factorization 2=15 ∨ n.factorization 2=17) :
    n=6 ∨ n=60 ∨ n=90 ∨ n=87360 := by
  let m := n.factorization 2
  have mpos : 0 < m := Nat.prime_two.factorization_pos_of_dvd h.2.ne'
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h)
  have pass : check m=true := by
    rcases tested with small | t | f | s
    · have within : m-1∈List.range 11 := List.mem_range.mpr (by change m≤11 at small; omega)
      have offset : m-1+1=m := by omega
      simpa only [offset] using (List.all_eq_true.mp first_eleven (m-1) within)
    · exact (show m=13 from t) ▸ exponent_thirteen
    · exact (show m=15 from f) ▸ exponent_fifteen
    · exact (show m=17 from s) ▸ exponent_seventeen
  have known := of_decide_eq_true (actual h pass)
  rcases known with a | b | c | d | rfl
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr (Or.inl c))
  · exact Or.inr (Or.inr (Or.inr d))
  · have fifth : Nat.factorization 146361946186458562560000 2=18 := by decide +kernel
    omega

theorem no_fifteen_or_seventeen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 2≠15 ∧ n.factorization 2≠17 := by
  have no (claim : n.factorization 2=15 ∨ n.factorization 2=17) : False := by
    have tested : n.factorization 2≤11 ∨ n.factorization 2=13 ∨ n.factorization 2=15 ∨ n.factorization 2=17 :=
      Or.inr (Or.inr claim)
    rcases classify_small h tested with rfl | rfl | rfl | rfl <;> revert claim <;> decide +kernel
  exact ⟨fun h15=>no (Or.inl h15),fun h17=>no (Or.inr h17)⟩

end OMA.BinarySearch
#print axioms OMA.BinarySearch.classify_small
#print axioms OMA.BinarySearch.no_fifteen_or_seventeen
