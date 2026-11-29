import DaySeedFive
import DayNineScreen

namespace OMA.SeedBudgets

theorem fermat_not_nine {P : Finset ℕ} {m q t : ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (fixed : base⊆P) (hq : q∈P) (outside : 547<q) (seed : q∣2^m+1)
    (level : 20≤t) (fermat : q∣2^(2^t)+1) (E : Balance m P) : ¬9∣q+1 := by
  intro shift
  have bound := cap_nine pr fixed hq outside seed E shift
  obtain ⟨k,form⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) (pr q hq).1 fermat
  exact OMA.FermatBudgetScreen.Nine.no_divisor level bound form (pr q hq).1 shift fermat

theorem one_three_in_successor {P : Finset ℕ} {m q t : ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (fixed : base⊆P) (hq : q∈P) (outside : 547<q) (seed : q∣2^m+1)
    (level : 20≤t) (fermat : q∣2^(2^t)+1) (residue : q%3=2) (E : Balance m P) :
    (q+1).factorization 3=1 := by
  have dv : 3∣q+1 := by omega
  have small := fermat_not_nine pr fixed hq outside seed level fermat E
  have lo := Nat.prime_three.factorization_pos_of_dvd (by omega : q+1≠0) dv
  have high : ¬2≤(q+1).factorization 3 := by
    intro h
    exact small ((Nat.prime_three.pow_dvd_iff_le_factorization (by omega : q+1≠0)).mpr h)
  omega

end OMA.SeedBudgets
#print axioms OMA.SeedBudgets.fermat_not_nine
#print axioms OMA.SeedBudgets.one_three_in_successor
