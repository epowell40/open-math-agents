import DayActualSeedNine
import DayEvenMillion

/-! Apply the exact successor result to every even exponent of two in the family. -/
namespace OMA.SeedBudgets
open scoped BigOperators

theorem even_exact_seed {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (even : Even (padicValNat 2 n)) :
    ∃! q : ℕ, q.Prime ∧ q∣2^(padicValNat 2 n)+1 ∧ q%3=2 ∧ 3∣q+1 ∧ ¬9∣q+1 := by
  have high := OMA.EvenMillion.even_divisibility h onlyThree seven even
  obtain ⟨single,weight⟩ := actual_seed_ledger h onlyThree seven high
  obtain ⟨q,one⟩ := Finset.card_eq_one.mp single
  have mem : q∈Exceptional (padicValNat 2 n) := one.symm ▸ Finset.mem_singleton_self _
  obtain ⟨inFactors,res⟩ := Finset.mem_filter.mp mem
  have prime := Nat.prime_of_mem_primeFactors inFactors
  have factor := Nat.dvd_of_mem_primeFactors inFactors
  rw [one,Finset.prod_singleton] at weight
  have nine : ¬9∣q+1 := by
    intro div
    have contra := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : q+1≠0)).mp
      (show 3^2∣q+1 from div)
    omega
  refine ⟨q,⟨prime,factor,res,by omega,nine⟩,?_⟩
  intro p hp
  obtain ⟨pp,pd,pm,_,_⟩ := hp
  have inside : p∈Exceptional (padicValNat 2 n) := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨pp,pd,by positivity⟩,pm⟩
  exact Finset.mem_singleton.mp (one ▸ inside)

end OMA.SeedBudgets
#print axioms OMA.SeedBudgets.even_exact_seed
