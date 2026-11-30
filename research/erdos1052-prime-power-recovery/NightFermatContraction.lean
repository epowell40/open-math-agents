import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1

/-! The contraction lemma below is the existing project proof by @Rexarrior,
reproduced with its immediate imports in a separate namespace for replay.
Source Git blob bf22047926b3ebf00e1942d828231050146f6de0, Apache 2.0. -/
namespace OMA.ExtremalContraction
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (prod_eq_two_mul sum_udiv_eq_prod sum_udiv_eq_sum_proper_add)

/-- Remove the simple prime `p = 2^a + 1` and lower the exponent of two by one.
Every other prime exponent is unchanged. -/
theorem contract {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 < padicValNat 2 n) (hp : p.Prime)
    (hseed : p = 2 ^ padicValNat 2 n + 1) (hp1 : n.factorization p = 1) :
    let m := n / (2 * p)
    Erdos1052.IsUnitaryPerfect m ∧
      padicValNat 2 m = padicValNat 2 n - 1 ∧
      m.factorization p = 0 ∧
      (∀ r, r ≠ 2 → r ≠ p → m.factorization r = n.factorization r) := by
  let a := padicValNat 2 n
  let m := n / (2 * p)
  change Erdos1052.IsUnitaryPerfect m ∧ padicValNat 2 m = a - 1 ∧
    m.factorization p = 0 ∧
    (∀ r, r ≠ 2 → r ≠ p → m.factorization r = n.factorization r)
  change p = 2 ^ a + 1 at hseed
  have ha2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h4 : 4 ≤ 2 ^ a := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ a from ha)
  have hp2 : p ≠ 2 := by omega
  have hn0 := h.2.ne'
  have h2n : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hpn : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hd : 2 * p ∣ n :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).mul_dvd_of_dvd_of_dvd h2n hpn
  have hmul : 2 * p * m = n := Nat.mul_div_cancel' hd
  have hm0 : m ≠ 0 := by
    intro hz
    apply hn0
    simpa [hz] using hmul.symm
  have hd0 : 2 * p ≠ 0 := Nat.mul_ne_zero (by decide) hp.ne_zero
  have hfac (r : ℕ) :
      n.factorization r =
        (if 2 = r then 1 else 0) + (if p = r then 1 else 0) + m.factorization r := by
    rw [← hmul, Nat.factorization_mul hd0 hm0,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hp.ne_zero,
      Nat.prime_two.factorization, hp.factorization]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
  have hm2 : m.factorization 2 = a - 1 := by
    have hf := hfac 2
    simp [hp2] at hf
    omega
  have hmp : m.factorization p = 0 := by
    have hf := hfac p
    simp [hp2.symm] at hf
    omega
  have hsame (r : ℕ) (hr2 : r ≠ 2) (hrp : r ≠ p) :
      m.factorization r = n.factorization r := by
    simpa [hr2.symm, hrp.symm] using (hfac r).symm
  have h2mem : 2 ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hm0⟩
  have hpmem : p ∉ m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hmp]
    simp
  have hprimes : n.primeFactors = insert p m.primeFactors := by
    rw [← hmul, Nat.primeFactors_mul hd0 hm0,
      Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) hp.ne_zero,
      Nat.prime_two.primeFactors, hp.primeFactors, Finset.union_assoc]
    simp only [Finset.singleton_union]
    rw [Finset.insert_comm 2 p, Finset.insert_eq_of_mem h2mem]
  have herase :
      (∏ r ∈ m.primeFactors.erase 2, (1 + r ^ n.factorization r)) =
        ∏ r ∈ m.primeFactors.erase 2, (1 + r ^ m.factorization r) := by
    apply Finset.prod_congr rfl
    intro r hr
    rw [hsame r (Finset.mem_erase.mp hr).1
      (fun he => hpmem (he ▸ Finset.mem_of_mem_erase hr))]
  let R := ∏ r ∈ m.primeFactors.erase 2, (1 + r ^ m.factorization r)
  have hbalance := prod_eq_two_mul h
  rw [hprimes, Finset.prod_insert hpmem, hp1, pow_one,
    ← Finset.mul_prod_erase m.primeFactors _ h2mem, ha2, herase] at hbalance
  change (1 + p) * ((1 + 2 ^ a) * R) = 2 * n at hbalance
  have hstep : a - 1 + 1 = a := by omega
  have hpow : 2 ^ a = 2 ^ (a - 1) * 2 := by
    calc
      2 ^ a = 2 ^ (a - 1 + 1) := by rw [hstep]
      _ = _ := pow_succ _ _
  have hid : (1 + p) * ((1 + 2 ^ a) * R) =
      (2 * p) * ((1 + 2 ^ (a - 1)) * R) := by
    rw [hseed, hpow]
    ring
  rw [hid, ← hmul] at hbalance
  have hcancel : (2 * p) * ((1 + 2 ^ (a - 1)) * R) = (2 * p) * (2 * m) := by
    exact hbalance.trans (mul_left_comm 2 (2 * p) m)
  have hprod : (∏ r ∈ m.primeFactors, (1 + r ^ m.factorization r)) = 2 * m := by
    rw [← Finset.mul_prod_erase m.primeFactors _ h2mem, hm2]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) hcancel
  have hs : (∑ r ∈ Erdos1052.properUnitaryDivisors m, r) + m = 2 * m := by
    rw [← sum_udiv_eq_sum_proper_add hm0, sum_udiv_eq_prod hm0]
    exact hprod
  refine ⟨⟨by omega, Nat.pos_of_ne_zero hm0⟩, ?_, hmp, hsame⟩
  rw [← Nat.factorization_def m Nat.prime_two, hm2]

end OMA.ExtremalContraction
#print axioms OMA.ExtremalContraction.contract
