import DaySeedBudgets

/-! Recover an actual unitary perfect number from an abstract squarefree balance.
The odd prime factors outside 3 are exactly those in the given finite set. -/
namespace OMA.SeedBudgets
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (sum_udiv_eq_prod sum_udiv_eq_sum_proper_add)

theorem realize {a : ℕ} {P : Finset ℕ} (pos : 0<a) (pr : ∀p∈P,p.Prime ∧ 3<p)
    (E : Balance a P) : ∃n : ℕ,Erdos1052.IsUnitaryPerfect n ∧
    (∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) ∧ n.factorization 3=7 ∧ padicValNat 2 n=a := by
  classical
  let n := 2^a*3^7*∏p∈P,p
  have ppos : 0<∏p∈P,p := Finset.prod_pos fun p hp => (pr p hp).1.pos
  have nz : n≠0 := by dsimp [n]; positivity
  have no2 : 2∉P := fun h => by have := (pr 2 h).2; omega
  have no3 : 3∉P := fun h => by have := (pr 3 h).2; omega
  have factors (q : ℕ) : n.factorization q =
      (if q=2 then a else 0)+(if q=3 then 7 else 0)+(if q∈P then 1 else 0) := by
    have fprod : (∏p∈P,p).factorization q=if q∈P then 1 else 0 := by
      rw [Nat.factorization_prod_apply (fun p hp => (pr p hp).1.ne_zero)]
      calc
        _ = ∑p∈P,(if p=q then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro p hp
          simp only [(pr p hp).1.factorization,Finsupp.single_apply]
        _ = _ := by simp
    dsimp only [n]
    rw [Nat.factorization_mul (by positivity) ppos.ne',Nat.factorization_mul (by positivity) (by decide)]
    simp only [Finsupp.add_apply,fprod,Nat.factorization_pow,Finsupp.smul_apply,
      Nat.prime_two.factorization,Nat.prime_three.factorization,Finsupp.single_apply]
    by_cases a2 : q=2
    · subst q; simp
    by_cases a3 : q=3
    · subst q; simp
    simp [a2,a3,Ne.symm a2,Ne.symm a3]
  have f2 : n.factorization 2=a := by simp [factors,no2]
  have f3 : n.factorization 3=7 := by simp [factors,no3]
  have fp (p : ℕ) (hp : p∈P) : n.factorization p=1 := by
    have gt := (pr p hp).2
    simp [factors,hp,show p≠2 by omega,show p≠3 by omega]
  have support : n.primeFactors=insert 2 (insert 3 P) := by
    ext q
    change q∈n.factorization.support ↔ _
    rw [Finsupp.mem_support_iff,factors]
    by_cases two : q=2 <;> by_cases three : q=3 <;> by_cases mem : q∈P <;> simp_all [Nat.ne_of_gt pos]
  have eq : (∏p∈n.primeFactors,(1+p^(n.factorization p)))=2*n := by
    rw [support,Finset.prod_insert (by simp [no2]),Finset.prod_insert no3,f2,f3]
    have tail : (∏p∈P,(1+p^(n.factorization p)))=∏p∈P,(p+1) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp only [fp p hp,pow_one,Nat.add_comm]
    rw [tail]
    dsimp only [n]
    unfold Balance at E
    rw [pow_succ 2 a] at E
    nlinarith only [E]
  have per : Erdos1052.IsUnitaryPerfect n := by
    have sum := (sum_udiv_eq_sum_proper_add nz).symm.trans ((sum_udiv_eq_prod nz).trans eq)
    exact ⟨by omega,Nat.pos_of_ne_zero nz⟩
  refine ⟨n,per,?_,f3,(Nat.factorization_def n Nat.prime_two).symm.trans f2⟩
  intro p
  constructor
  · rintro ⟨prime,ne2,sq⟩
    by_contra ne3
    have v := (prime.pow_dvd_iff_le_factorization nz).mp sq
    rw [factors] at v
    by_cases mem : p∈P <;> simp_all
  · rintro rfl
    exact ⟨Nat.prime_three,by decide,(Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩

end OMA.SeedBudgets
#print axioms OMA.SeedBudgets.realize
