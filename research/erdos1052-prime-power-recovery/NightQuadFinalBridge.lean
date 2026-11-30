import NightQuadConditional
import OfficialThirteen
import BinaryExponent14Result

/-! Join the official classification through 13 with the checked exclusions
of binary exponents 14, 15 and 17 before applying the compressed search. -/
namespace OMA.PerfectRecovery
theorem new_binary_range {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (new : ¬oneOfFive n) :
    16 ≤ n.factorization 2 ∧ n.factorization 2 ≠ 17 := by
  have large : ¬n.factorization 2 ≤ 13 := by
    intro few
    rcases OMA.W9Exp3.classify n h few with eq|eq|eq|eq <;> apply new <;> apply Or.inl <;> simp [oneOfFour,eq]
  have no14 := OMA.BinaryDemand.no_exponent_14 h
  obtain ⟨no15,no17⟩ := OMA.BinarySearch.no_fifteen_or_seventeen h
  exact ⟨by omega,no17⟩

theorem new_shape_65536 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (new : ¬oneOfFive n) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ powerfulPart n=65536*(a^2*b^3) :=
  compressed_shape_16 h (new_binary_range h new).1 (new_binary_range h new).2

theorem classify_quad_from_rows {limit endB : ℕ} (all : OMA.QuadProfiles.rows limit 1 endB) (ceiling : limit < endB^3)
    {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (small : powerfulPart n≤65536*limit) : oneOfFive n := by
  by_contra new
  obtain ⟨high,no17⟩ := new_binary_range h new
  exact new (quad_five_from_rows all ceiling h high no17 small)
end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.classify_quad_from_rows
