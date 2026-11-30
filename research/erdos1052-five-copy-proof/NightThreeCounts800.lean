import NightProjectRange800
import NightTwoCases

/-! Join the checked five-copy and seven-copy certificates to the existing project sieve. -/
namespace OMA.ThreeCounts

theorem survivors_through_eight_hundred {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (new : n≠90) (bound : n.factorization 3≤800) :
    n.factorization 3 ∈ ([11,13,19,764] : List ℕ) := by
  have earlier := OMA.TwoCases.survivors h only new
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases earlier with e|e|e|more
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr (project_range h only more bound)))

theorem survivors_through_763 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (new : n≠90) (bound : n.factorization 3≤763) :
    n.factorization 3=11 ∨ n.factorization 3=13 ∨ n.factorization 3=19 := by
  have result := survivors_through_eight_hundred h only new (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at result
  omega

end OMA.ThreeCounts
#print axioms OMA.ThreeCounts.survivors_through_eight_hundred
#print axioms OMA.ThreeCounts.survivors_through_763
