import Gap69Result
import DayOddBridge
import DayEvenMillion
import DaySeedBudgets

namespace OMA.Gap69
open scoped BigOperators

theorem six_allowance : OMA.SeedBudgets.Bound (3^6) (2^69) := by
  intro P pr fixed ledger below
  simpa only [Nat.mul_assoc] using exponent69 P pr fixed ledger below

/-- Answers the six-factor subproblem as originally formulated in the project. -/
theorem project_gap :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.H1 := by
  intro P pr fixed ledger below
  simpa only [Nat.mul_assoc] using (sharp_exponent 256).mpr (by decide) P pr fixed ledger below

theorem exponent_multiple_of_million {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7) :
    1048576∣padicValNat 2 n := by
  have even := (Nat.even_or_odd (padicValNat 2 n)).resolve_right
    (OMA.OddViaSix.no_odd project_gap perfect onlyThree seven)
  exact OMA.EvenMillion.even_divisibility perfect onlyThree seven even

theorem exponent_at_least_million {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7) :
    1048576≤padicValNat 2 n := by
  have lo := OMA.SmallSevenExponents.unitary_exponent perfect onlyThree seven
  exact Nat.le_of_dvd (by omega) (exponent_multiple_of_million perfect onlyThree seven)

end OMA.Gap69
#print axioms OMA.Gap69.six_allowance
#print axioms OMA.Gap69.project_gap
#print axioms OMA.Gap69.exponent_multiple_of_million
#print axioms OMA.Gap69.exponent_at_least_million
