import NightFamilyUpperRange
import NightQuadFinalBridge

/-! All remaining unitary perfect numbers belong to the seven explicitly
scaled families. The exclusions of binary exponents 14, 19 and 21 enter here. -/
namespace OMA.PerfectRecovery
theorem all_families {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (new : ¬oneOfFive n) : inFamilies (powerfulPart n) := by
  obtain ⟨high,no17⟩ := new_binary_range h new
  exact upper_range_families h high no17
end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.all_families
