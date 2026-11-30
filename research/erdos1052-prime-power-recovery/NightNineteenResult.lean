import NightDemandActual
import NightLevel19

/-! Exclusion of the binary exponent nineteen, for all unitary perfect numbers. -/
namespace OMA.BinaryDemand
theorem no_nineteen {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : n.factorization 2 ≠ 19 := by
  intro e
  have pass : check Level19.hints (n.factorization 2)=true := e ▸ Level19.checked
  have known := of_decide_eq_true (actual h pass)
  rcases known with rfl | rfl | rfl | rfl | rfl <;> revert e <;> decide +kernel
end OMA.BinaryDemand
#print axioms OMA.BinaryDemand.no_nineteen
