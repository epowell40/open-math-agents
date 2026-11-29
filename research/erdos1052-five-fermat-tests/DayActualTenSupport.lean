import DayTenSupport
import DaySixApplications

namespace OMA.SupportForcing
open Finset

theorem actual_support {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7) :
    nine⊆n.primeFactors ∧ (∏p∈nine,p)∣n ∧ (37∣n ∨ 43∣n) := by
  have high := OMA.Gap69.exponent_multiple_of_million h onlyThree seven
  exact ⟨nine_support_high h onlyThree seven high,nine_product_high h onlyThree seven high,
    companion_high h onlyThree seven high⟩

end OMA.SupportForcing
#print axioms OMA.SupportForcing.actual_support
