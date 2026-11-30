import FiveSearchCore
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! The five-copy search applies to the full prime set of any actual candidate. -/
namespace OMA.FiveCopies
open Finset Search
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

def Balance (m : ℕ) (P : Finset ℕ) : Prop :=
  (2^m+1)*244*(∏p∈P,(p+1))=2^(m+1)*243*∏p∈P,p

theorem actual {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (five : n.factorization 3=5) :
    ∃ P : Finset ℕ, (∀p∈P,p.Prime ∧ 3<p) ∧ Balance (n.factorization 2) P := by
  have hn0 : n≠0 := h.2.ne'
  have hs : ∀r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr two three
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬2≤n.factorization r := fun he =>
      three ((onlyThree r).mp ⟨pr,two,(pr.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have dv : 3∣n := Nat.dvd_of_factorization_pos (by rw [five]; norm_num)
  have mem : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,dv,hn0⟩
  obtain ⟨raw,E⟩ := kernel_balance_one h mem (by decide) hs
  rw [five] at E
  refine ⟨_,?_,E⟩
  intro p hp
  obtain ⟨pr,p2⟩ := raw p hp
  have p3 : p ≠ 3 := fun eq => (mem_filter.mp hp).2 (mem_singleton.mpr eq)
  have := pr.two_le
  exact ⟨pr,by omega⟩

theorem conditions {m : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (E : Balance m P) :
    core⊆P ∧ (∏p∈P,(p+1))∣2^(m+1)*3^5*∏p∈P.erase 61,p := by
  unfold Balance at E
  have pp : Nat.Prime 61 := by decide
  have dr : 61∣2^(m+1)*243*∏p∈P,p := E ▸ dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (by decide : 61∣244) _) _
  have n2 : ¬61∣2^(m+1) := fun d => (by decide : ¬61∣2) (pp.dvd_of_dvd_pow d)
  have n243 : ¬61∣2^(m+1)*243 := fun d => (by decide : ¬61∣243) ((pp.dvd_mul.mp d).resolve_left n2)
  obtain ⟨q,hq,div⟩ := (pp.prime.dvd_finsetProd_iff id).mp ((pp.dvd_mul.mp dr).resolve_left n243)
  have mem : 61∈P := ((Nat.prime_dvd_prime_iff_eq pp (pr q hq).1).mp div) ▸ hq
  have prod := Finset.mul_prod_erase P (fun p : ℕ => p) mem
  have small : 4*(2^m+1)*(∏p∈P,(p+1))=2^(m+1)*243*∏p∈P.erase 61,p := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<61)
    calc
      _ = (2^m+1)*244*(∏p∈P,(p+1)) := by ring
      _ = _ := E
      _ = _ := by rw [←prod]; ring
  have ledger : (∏p∈P,(p+1))∣2^(m+1)*3^5*∏p∈P.erase 61,p :=
    ⟨4*(2^m+1),small.symm.trans (Nat.mul_comm ..)⟩
  have rules := (ledger_facts pr ledger).1
  have mem31 := rules.step 31 (by decide) (by decide) 61 mem (by decide)
  refine ⟨?_, ledger⟩
  intro p hp
  simp only [Search.core, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact mem31
  · exact mem

theorem high_impossible (root : impossible initial) {m : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ 3<p) (E : Balance m P) (hm : 64 ≤ m) : False := by
  obtain ⟨base,ledger⟩ := conditions pr E
  have full : (2^m+1)*(244*(∏p∈P,(p+1)))=2^m*(486*∏p∈P,p) := by
    calc
      _ = (2^m+1)*244*(∏p∈P,(p+1)) := by ring
      _ = _ := E
      _ = _ := by rw [pow_succ 2 m]; ring
  have pos : 0<244*(∏p∈P,(p+1)) := Nat.mul_pos (by decide) (Finset.prod_pos fun p _ => Nat.succ_pos p)
  have below : 244*(∏p∈P,(p+1))<486*(∏p∈P,p) := by
    by_contra! opp
    have le := Nat.mul_le_mul_left (2^m) opp
    nlinarith only [le,full,pos]
  have near {B b x y : ℕ} (hB : B≤b) (hb : 0<b) (h : (b+1)*x=b*y) : B*y≤(B+1)*x := by
    have e : B*(b+1)≤(B+1)*b := by nlinarith only [hB]
    refine Nat.le_of_mul_le_mul_left ?_ hb
    calc
      b*(B*y) = B*((b+1)*x) := by rw [h]; ring
      _ = (B*(b+1))*x := by ring
      _ ≤ ((B+1)*b)*x := Nat.mul_le_mul_right x e
      _ = b*((B+1)*x) := by ring
  have low := near (Nat.pow_le_pow_right (by decide : 0<2) hm) (by positivity) full
  have out := finish root pr base ⟨_,ledger⟩ below
  exact (not_lt_of_ge (by simpa only [Nat.mul_assoc] using low)) out

end OMA.FiveCopies
#print axioms OMA.FiveCopies.actual
#print axioms OMA.FiveCopies.conditions
#print axioms OMA.FiveCopies.high_impossible
