import NightScaledFamilies

/-! Assemble the repeated-part shapes from an allowed binary exponent. -/
namespace OMA.PerfectRecovery
def inFamilies (k : ℕ) :=
    scaledBy k 1048576 ∨
    scaledBy k (262144*5^2) ∨ scaledBy k (262144*5^3) ∨
    scaledBy k (262144*109^2) ∨ scaledBy k (262144*109^3) ∨
    scaledBy k (65536*65537^2) ∨ scaledBy k (65536*65537^3)

theorem families_of_range {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (high : 16≤n.factorization 2) (no17 : n.factorization 2≠17)
    (no19 : n.factorization 2≠19) (no21 : n.factorization 2≠21) : inFamilies (powerfulPart n) := by
  by_cases e16 : n.factorization 2=16
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (sixteen_families h e16)))))
  by_cases e18 : n.factorization 2=18
  · rcases eighteen_families h e18 with (five|five)|(hundred|hundred)
    · exact Or.inr (Or.inl five)
    · exact Or.inr (Or.inr (Or.inl five))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hundred)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hundred))))
  · exact Or.inl (high_family h (by omega) no21)
end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.families_of_range
