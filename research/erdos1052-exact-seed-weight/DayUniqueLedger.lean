import DaySeedBudgets

/-! Combine the seed count and the three-seed exclusion with a bound on
the successor of a divisor of the exact Fermat layer. -/
namespace OMA.SeedBudgets
open scoped BigOperators

def Exceptional (m : ℕ) := (2^m+1).primeFactors.filter (fun p => p%3=2)

theorem exact_seed_ledger {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (seven : n.factorization 3=7)
    (high : 1048576∣padicValNat 2 n)
    (noThree : (Exceptional (padicValNat 2 n)).card≠3)
    (one : ∀{P : Finset ℕ} {m q t : ℕ}, (∀p∈P,p.Prime ∧ 3<p) → base⊆P →
      q∈P → 547<q → q∣2^m+1 → 20≤t → q∣2^(2^t)+1 → q%3=2 → Balance m P →
      (q+1).factorization 3=1) :
    (Exceptional (padicValNat 2 n)).card=1 ∧
    (∏r∈Exceptional (padicValNat 2 n), (r+1)).factorization 3=1 := by
  have lo := OMA.SmallSevenExponents.unitary_exponent h onlyThree seven
  obtain ⟨P,pr,no3,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.value_balance h onlyThree seven
  generalize hm : padicValNat 2 n=m at high noThree lo E ⊢
  obtain ⟨fixed,primes,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1.support_points pr no3 (by omega) E
  have four : 4∣m := (by decide : 4∣1048576).trans high
  obtain ⟨_,sub,odd,_,bound⟩ := ThreeSevenSeedCount.seed_count (by omega : 0 < m) four pr no3 E
  have upper : (Exceptional m).card≤4 := bound (fixed (by decide))
  change Odd (Exceptional m).card at odd
  obtain ⟨u,hu⟩ := odd
  have single : (Exceptional m).card=1 := by omega
  refine ⟨single,?_⟩
  obtain ⟨q,singleton⟩ := Finset.card_eq_one.mp single
  have inside : q∈Exceptional m := singleton.symm ▸ Finset.mem_singleton_self _
  have detail := Finset.mem_filter.mp inside
  have prime := Nat.prime_of_mem_primeFactors detail.1
  have seed := Nat.dvd_of_mem_primeFactors detail.1
  have unique (p : ℕ) (pp : p.Prime) (pd : p∣2^m+1) (pm : p%3=2) : p=q := by
    have member : p∈Exceptional m := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨pp,pd,by positivity⟩,pm⟩
    exact Finset.mem_singleton.mp (singleton ▸ member)
  obtain ⟨t,b,hb,meq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=m) (by omega) 2 (by decide)
  have pos : 0<(2:ℕ)^t := by positivity
  have level : 20≤t := by
    by_contra! smaller
    have d : 2^(t+1)∣m := (pow_dvd_pow 2 (by omega : t+1≤20)).trans high
    rw [meq,pow_succ] at d
    exact hb (Nat.dvd_of_mul_dvd_mul_left pos d)
  have layer : m%(2*2^t)=2^t := by
    rw [meq,Nat.mul_comm 2 (2^t),Nat.mul_mod_mul_left,show b%2=1 by omega,Nat.mul_one]
  have fermat := ThreeSevenLayers.unique_layer unique (dvd_pow_self 2 (by omega : t≠0)) layer
  obtain ⟨k,form⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) prime fermat
  have kp : 0<k := by
    by_contra! neg
    rw [show k=0 by omega,Nat.zero_mul,Nat.zero_add] at form
    exact prime.ne_one form
  have large : 547<q := by
    have h := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 10≤t+2)
    have grow := Nat.le_mul_of_pos_left (2^(t+2)) kp
    omega
  rw [singleton,Finset.prod_singleton]
  exact one primes fixed (sub inside) large seed level fermat detail.2 E

end OMA.SeedBudgets
#print axioms OMA.SeedBudgets.exact_seed_ledger
