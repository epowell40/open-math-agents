import DaySeedBudgets
import DayFastResult

namespace OMA.SeedBudgets
open scoped BigOperators

/-- A seed consuming two factors of three is below the five-factor threshold. -/
theorem cap_nine {P : Finset ℕ} {m q : ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (fixed : base⊆P) (hq : q∈P) (outside : 547<q) (seed : q∣2^m+1) (E : Balance m P)
    (shift : 9∣q+1) : q≤2^51 := by
  have b : Bound (3^5) (2^51) := fun _ h1 h2 h3 h4 => OMA.FiveFactorGap.Search.sharp_upper h1 h2 h3 h4
  exact seed_cap b pr fixed hq outside seed shift (by decide : 9*3^5=3^7) E (by decide)

end OMA.SeedBudgets
#print axioms OMA.SeedBudgets.cap_nine
