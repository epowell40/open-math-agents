import DayFinalFiveFermat
import DayDenominatorBound

/-! The seven-copy family requires at least twenty-seven distinct primes. -/
namespace OMA.Gap69
open Finset OMA.FermatPaths OMA.FermatPaths.DenominatorBound OMA.SupportForcing
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 600000

private def fixed (q : ℕ) := insert q (insert 3 nine)
private def weight (p : ℕ) : ℕ := if p=3 then 2187 else p

private theorem support_count {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (choice : q=37 ∨ q=43) (qm : q∈n.primeFactors) (allNine : nine⊆n.primeFactors) :
    27≤n.primeFactors.card := by
  let B := fixed q
  let S := n.primeFactors \ B
  let v := fun p : ℕ => p^(n.factorization p)
  have m3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,(dvd_pow_self 3 (by decide : 2≠0)).trans ((onlyThree 3).mpr rfl).2.2,h.2.ne'⟩
  have sub : B⊆n.primeFactors := Finset.insert_subset qm (Finset.insert_subset m3 allNine)
  have info : B.card=11 ∧ 2∉B ∧ 30*(∏p∈B,weight p)<2^64 := by
    rcases choice with rfl|rfl <;> decide +kernel
  have only : Only n 3 := fun p pr pg sq => (onlyThree p).mp ⟨pr,by omega,sq⟩
  have simple (p : ℕ) (pm : p∈B) : v p=weight p := by
    by_cases eq : p=3
    · subst p; simp [v,weight,seven]
    have ne2 : p≠2 := fun e => info.2.1 (e ▸ pm)
    have low := (Nat.prime_of_mem_primeFactors (sub pm)).two_le
    have cs := simple_at h only (sub pm) (by omega) eq
    change 1+v p=p+1 at cs
    simp only [weight,if_neg eq]
    omega
  let P := ∏p∈B,v p
  let A := ∏p∈B,(v p+1)
  have Pval : P=∏p∈B,weight p := Finset.prod_congr rfl simple
  have pos (p : ℕ) (pm : p∈n.primeFactors) : 0<v p := pow_pos (Nat.prime_of_mem_primeFactors pm).pos _
  have pp : 0<P := Finset.prod_pos (fun p pm => pos p (sub pm))
  have ap : 0<A := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  have ptotal : (∏p∈S,v p)*P=n := (Finset.prod_sdiff sub).trans (Nat.prod_factorization_pow_eq_self h.2.ne')
  have eq := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  simp_rw [Nat.add_comm 1] at eq
  have atotal : (∏p∈S,(v p+1))*A=2*n := (Finset.prod_sdiff sub).trans eq
  have bal : A*(∏p∈S,(v p+1))=2*P*(∏p∈S,v p) := by
    rw [←ptotal] at atotal; nlinarith only [atotal]
  have mem : 2∈S := Finset.mem_sdiff.mpr ⟨two_member h,info.2.1⟩
  by_contra! small
  have card : S.card≤15 := by
    change (n.primeFactors \ B).card≤15
    rw [Finset.card_sdiff_of_subset sub,info.1]; omega
  have bound := factor_bound (S:=S) (v:=v) (A:=A) (P:=P) (C:=30) 14 card (by omega)
    (fun p pm => pos p (Finset.mem_sdiff.mp pm).1) ap pp bal 2 mem
  have base : 30*P<2^64 := by rw [Pval]; exact info.2.2
  have top := Nat.pow_lt_pow_left base (by decide : 2^14≠0)
  change (30*P)^(2^14)<(2^64:ℕ)^(2^14) at top
  rw [←pow_mul,show 64*2^14=1048576 by decide] at top
  have huge := Nat.pow_le_pow_right (n:=2) (by decide) (exponent_at_least_million h onlyThree seven)
  change 2^(n.factorization 2)≤_ at bound
  rw [Nat.factorization_def n Nat.prime_two] at bound
  exact (not_lt_of_ge huge) (bound.trans_lt top)

theorem at_least_twenty_seven {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7) :
    27≤n.primeFactors.card := by
  obtain ⟨nine,_,left|right⟩ := actual_support h onlyThree seven
  · exact support_count h onlyThree seven (Or.inl rfl) (Nat.mem_primeFactors.mpr ⟨by norm_num,left,h.2.ne'⟩) nine
  · exact support_count h onlyThree seven (Or.inr rfl) (Nat.mem_primeFactors.mpr ⟨by norm_num,right,h.2.ne'⟩) nine
end OMA.Gap69
#print axioms OMA.Gap69.at_least_twenty_seven
