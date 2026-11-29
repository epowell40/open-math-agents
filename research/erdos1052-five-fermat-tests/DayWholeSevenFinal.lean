import DayWholeSevenProject
import DaySixApplications

/-! With the six-factor theorem checked, the single named arithmetic test
is sufficient for the entire family with only 3 repeated to multiplicity seven. -/
namespace OMA.ReservedSeven
open Search

theorem excludes_seven_if_check_true (factor : ℕ → ℕ) (pick : State → Option Offer)
    (fuel : ℕ) (accepted : smartWalk factor pick (fun _ => false) fuel initial=true)
    {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) : n.factorization 3≠7 := by
  intro seven
  have cert : Certified initial := certified_walk factor pick (fun _ => false)
    (fun _ h => by simp at h) fuel initial accepted
  exact excludes_high_of_certificate cert perfect onlyThree seven
    (OMA.Gap69.exponent_multiple_of_million perfect onlyThree seven)

end OMA.ReservedSeven
#print axioms OMA.ReservedSeven.excludes_seven_if_check_true
