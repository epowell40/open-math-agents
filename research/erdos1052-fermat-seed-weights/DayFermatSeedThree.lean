import DaySeedConcrete
import DayFermatBound43From20

/-! Apply the progression screen to a seed in the original balance equation. -/
namespace OMA.SeedBudgets

theorem fermat_not_twenty_seven {P : Finset ℕ} {m q t : ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (fixed : base⊆P) (hq : q∈P) (outside : 547<q) (seed : q∣2^m+1)
    (level : 20≤t) (fermat : q∣2^(2^t)+1) (E : Balance m P) : ¬27∣q+1 := by
  intro shift
  have bound := cap_twenty_seven pr fixed hq outside seed E shift
  obtain ⟨k,form⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) (pr q hq).1 fermat
  exact OMA.FermatBudgetScreen.DayFermatBound43From20.no_divisor level bound form (pr q hq).1 shift fermat

end OMA.SeedBudgets
#print axioms OMA.SeedBudgets.fermat_not_twenty_seven
