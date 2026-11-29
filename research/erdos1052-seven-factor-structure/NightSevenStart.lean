import DayActualTenSupport
import DayReservedCore

namespace OMA.NightSeven
open Finset OMA.ReservedSeven.Search
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

/-- Record the exact odd-prime set, so that every subsequent exclusion transfers to n. -/
theorem actual {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7) :
    ∃P : Finset ℕ, (∀p, p.Prime → 3<p → (p∈P ↔ p∣n)) ∧ (∀p∈P,p.Prime ∧ 3<p) ∧
      core⊆P ∧ OMA.SeedBudgets.Balance (padicValNat 2 n) P := by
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
  refine ⟨_,?_,pr,base,E⟩
  intro p pp pg
  constructor
  · intro hp
    exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  · intro dv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr ⟨pp,dv,hn0⟩⟩,?_⟩
    simpa only [Finset.mem_singleton] using (show p≠3 by omega)

/-- The common search hypotheses derived from the exact balance. -/
theorem conditions {m : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (base : core⊆P) (high : 1048576∣m) (E : OMA.SeedBudgets.Balance m P) :
    Conditions 64 P ∧ ∑p∈P,cost p≤7 := by
  have big := OMA.SmallSevenExponents.balance_exponent pr E
  have seed : ∃q∈P,isSeed q=true := OMA.H3Seven.Profile.seed_high pr high E
  obtain ⟨rules,ends,total⟩ := ledger_facts pr (OMA.H3Seven.Profile.ledger (base (by decide)) E)
  have full : (2^m+1)*(2188*∏p∈P,(p+1))=2^m*(4374*∏p∈P,p) := by
    calc
      _ = (2^m+1)*(1+3^7)*∏p∈P,(p+1) := by ring
      _ = _ := E.trans (by rw [pow_succ 2 m]; ring)
  have pos : 0<2188*(∏p∈P,(p+1)) := Nat.mul_pos (by decide) (Finset.prod_pos fun p _ => Nat.succ_pos p)
  have below : 2188*(∏p∈P,(p+1))<4374*(∏p∈P,p) := by
    by_contra! opposite
    have le := Nat.mul_le_mul_left (2^m) opposite
    nlinarith only [le,full,pos]
  have near := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.near_full
    (B:=2^69) (Nat.pow_le_pow_right (by decide) (by omega : 69 ≤ m)) (by positivity) full
  have used : ∑p∈core,cost p=3 := by decide
  have split := Finset.sum_sdiff (f:=cost) base
  exact ⟨⟨base,rules,ends,by omega,seed,ledger_mass pr below (by simpa only [Nat.mul_assoc] using near)⟩,total⟩

/-- A checked search may start with any compulsory set. A prime is unavailable
when another member already uses it, or when it is the distinguished 547. -/
theorem fixed_fit {P Q : Finset ℕ} (C : Conditions 64 P) (total : ∑p∈P,cost p≤7)
    (s : State) (sub : Q⊆P) (base : core⊆Q) (free : s.free.toFinset⊆Q)
    (cut : s.cut=3) (spent : 7≤(∑p∈Q,cost p)+s.budget) (small : s.budget≤4)
    (assigned : ∀q∈Q, q∈s.free ∨ q=547 ∨ ∃r∈Q,q∣r+1)
    (pos : 0<s.den) (ratio : (∏q∈Q,ab q)=(s.num:ℚ)/s.den) : Fits C Q s := by
  refine ⟨⟨sub,base,free,?_,?_,?_,small⟩,pos,ratio⟩
  · intro p hp
    rw [cut]
    exact (C.rules.prime p (Finset.mem_sdiff.mp hp).1).2
  · intro p hp q hq pr gt dv
    obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
    rcases assigned q hq with ok|rfl|⟨r,hr,consumed⟩
    · exact ok
    · exact False.elim (C.closed p pP dv)
    · exact False.elim (pQ ((C.rules.single q pr gt p pP r (sub hr) dv consumed) ▸ hr))
  · have split := Finset.sum_sdiff (f:=cost) sub
    omega

end OMA.NightSeven
#print axioms OMA.NightSeven.actual
#print axioms OMA.NightSeven.conditions
#print axioms OMA.NightSeven.fixed_fit
