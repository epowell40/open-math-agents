import DaySeedBudgets
import DayFourP061
import ThreeFactorSharp

namespace OMA.SeedBudgets
open scoped BigOperators

/-- An exterior seed cannot consume four factors of three in its successor. -/
theorem not_eighty_one {P : Finset ℕ} {m q : ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (fixed : base⊆P) (hq : q∈P) (outside : 547<q) (seed : q∣2^m+1) (E : Balance m P) :
    ¬81∣q+1 := by
  intro shift
  have b : Bound (3^3) (2^4) := fun _ h1 h2 h3 h4 => OMA.ThreeFactorGap.Search.sharp_upper h1 h2 h3 h4
  have bound := seed_cap b pr fixed hq outside seed shift (by decide : 81*3^3=3^7) E (by decide)
  norm_num at bound
  omega

/-- A seed consuming three factors of three is below the four-factor threshold. -/
theorem cap_twenty_seven {P : Finset ℕ} {m q : ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (fixed : base⊆P) (hq : q∈P) (outside : 547<q) (seed : q∣2^m+1) (E : Balance m P)
    (shift : 27∣q+1) : q≤2^43 := by
  have b : Bound (3^4) (2^43) := fun _ h1 h2 h3 h4 => OMA.FourFactorGap.Search.sharp_upper h1 h2 h3 h4
  exact seed_cap b pr fixed hq outside seed shift (by decide : 27*3^4=3^7) E (by decide)

end OMA.SeedBudgets
#print axioms OMA.SeedBudgets.not_eighty_one
#print axioms OMA.SeedBudgets.cap_twenty_seven
