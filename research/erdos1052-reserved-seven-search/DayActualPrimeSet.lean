import DayH3Profile

/-! Keep the link to the original number in @nocluetoday's value-balance
argument (PR 50413), using the project's earlier kernel_balance_one lemma. -/
namespace OMA.SupportForcing
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

theorem actual_set {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7) :
    ∃P : Finset ℕ, (∀p∈P,p∣n) ∧ (∀p∈P,p.Prime ∧ 3<p) ∧
      ({5,7,23,137,547} : Finset ℕ)⊆P ∧ OMA.SeedBudgets.Balance (padicValNat 2 n) P := by
  have hn0 : n≠0 := h.2.ne'
  have hs : ∀r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr two three
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬2≤n.factorization r := fun he =>
      three ((onlyThree r).mp ⟨pr,two,(pr.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have dv : 3∣n := Nat.dvd_of_factorization_pos (by rw [seven]; norm_num)
  have mem : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,dv,hn0⟩
  obtain ⟨raw,E⟩ := kernel_balance_one h mem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two,seven] at E
  have big := OMA.SmallSevenExponents.unitary_exponent h onlyThree seven
  obtain ⟨base,pr,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.support_points
    raw (fun h3 => (Finset.mem_filter.mp h3).2 (Finset.mem_singleton_self 3)) (by omega) E
  exact ⟨_,fun _ hp => Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1),
    pr,base,E⟩

theorem force19_of_gap (gap : OMA.H3Seven.Profile.Gap) {m : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ 3<p) (base : OMA.H3Seven.Search.core⊆P) (big : 69 ≤ m)
    (high : 1048576∣m) (E : OMA.SeedBudgets.Balance m P) : 19∈P := by
  by_contra missing
  have h547 : 547∈P := base (by decide)
  have full : (2^m+1)*(2188*∏p∈P,(p+1))=2^m*(4374*∏p∈P,p) := by
    calc
      _ = (2^m+1)*(1+3^7)*∏p∈P,(p+1) := by ring
      _ = _ := E.trans (by rw [pow_succ 2 m]; ring)
  have pos : 0<2188*(∏p∈P,(p+1)) :=
    Nat.mul_pos (by decide) (Finset.prod_pos fun p _ => Nat.succ_pos p)
  have below : 2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) := by
    by_contra! opposite
    have le := Nat.mul_le_mul_left (2^m) opposite
    nlinarith only [le,full,pos]
  have far := gap pr base missing ⟨m+1,OMA.H3Seven.Profile.ledger h547 E⟩
    (Or.inl (OMA.H3Seven.Profile.seed_high pr high E)) below
  have near := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.near_full
    (B:=2^69) (Nat.pow_le_pow_right (by decide) big) (by positivity) full
  exact (not_lt_of_ge near) (by simpa only [Nat.mul_assoc] using far)

end OMA.SupportForcing
#print axioms OMA.SupportForcing.actual_set
#print axioms OMA.SupportForcing.force19_of_gap
