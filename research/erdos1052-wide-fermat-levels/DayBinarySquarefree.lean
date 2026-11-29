import DayBinaryGcd
import Mathlib.Data.Nat.Squarefree

/-! If the exceptional prime misses the binary component, that component is
squarefree and its exponent is coprime to it. This covers every even binary
exponent with only 3 repeated among the odd primes. -/
namespace OMA.FermatPaths

theorem absent_binary_prime {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n z)
    (absent : ¬z∣2^(padicValNat 2 n)+1) :
    Squarefree (2^(padicValNat 2 n)+1) ∧ Nat.Coprime (padicValNat 2 n) (2^(padicValNat 2 n)+1) := by
  let m := padicValNat 2 n
  have pos : 0 < m := by
    change 0 < padicValNat 2 n
    rw [←Nat.factorization_def n Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors (two_member h))
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q qp sq
    have qa : q∣2^m+1 := (dvd_mul_right q q).trans sq
    have gt : 2<q := by
      have lower := qp.two_le
      by_contra! small
      have eq : q=2 := by omega
      have two := dvd_pow_self 2 pos.ne'
      rw [eq] at qa
      omega
    have square : q^2∣n := by
      apply ((cop_two qp gt).pow_left 2).dvd_of_dvd_mul_left
      apply dvd_trans _ (component_dvd h (two_member h))
      simpa only [pow_two,component,Nat.factorization_def n Nat.prime_two,Nat.add_comm] using sq
    exact absent (only q qp gt square ▸ qa)
  · apply Nat.coprime_of_dvd
    intro q qp qm qa
    obtain ⟨gt,square⟩ := binary_gcd_prime_repeats h qp (Nat.dvd_gcd qm qa)
    exact absent (only q qp gt square ▸ qa)

theorem only_three_even_binary {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Only n 3)
    (even : Even (padicValNat 2 n)) :
    Squarefree (2^(padicValNat 2 n)+1) ∧ Nat.Coprime (padicValNat 2 n) (2^(padicValNat 2 n)+1) := by
  apply absent_binary_prime h only
  obtain ⟨k,hk⟩ := even
  have mod3 : (2^(padicValNat 2 n)+1)%3=2 := by
    rw [hk,show k+k=2*k by omega,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  omega

end OMA.FermatPaths
#print axioms OMA.FermatPaths.absent_binary_prime
#print axioms OMA.FermatPaths.only_three_even_binary
