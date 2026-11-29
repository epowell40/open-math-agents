import DaySevenMultFive
import DaySevenLocation
import DaySeedLevel39
import DaySixApplications

/-! Apply the common odd-divisor restrictions to the actual exponent-seven family. -/
namespace OMA.SevenMultipliers

theorem actual_exclusions {n d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (selected : d∈({15,35,63,125,147,161,231,425,475} : Finset ℕ)) : ¬d∣padicValNat 2 n := by
  have high := OMA.Gap69.exponent_multiple_of_million h onlyThree seven
  have ceiling := OMA.SeedBudgets.no_multiple_39_of_six OMA.Gap69.six_allowance h onlyThree seven
  obtain ⟨t,level⟩ := exists_level h onlyThree seven
  have location := location_of_ceiling h onlyThree high ceiling level
  have C : Case n := ⟨h,fun p pr gt sq => (onlyThree p).mp ⟨pr,by omega,sq⟩,seven⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at selected
  rcases selected with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact five_omit15 C location level
  · exact five_omit35 C location level
  · exact five_omit63 C location level
  · exact five_omit125 C location level
  · exact five_omit147 C location level
  · exact five_omit161 C location level
  · exact five_omit231 C location level
  · exact five_omit425 C location level
  · exact five_omit475 C location level

end OMA.SevenMultipliers
#print axioms OMA.SevenMultipliers.actual_exclusions
