import Profiles1000000Result

/-! The fifth classical example has repeated prime powers whose product exceeds a million. -/
namespace OMA.PerfectRecovery

theorem four_under_million {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (small : powerfulPart n ≤ 1000000) : oneOfFour n := by
  rcases classify1000000 perfect small with four | rfl
  · exact four
  · have part : powerfulPart 146361946186458562560000 = 163840000 :=
      (fromPowerfulPart_iff.mp (by decide +kernel :
        fromPowerfulPart 163840000 = some 146361946186458562560000)).2
    omega

end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.four_under_million
