import NightPrimePairRule

/-! Multiplication by two primes cannot make three consecutive perfect-to-perfect steps. -/
namespace OMA.PrimePairSteps
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)

theorem large_fresh {m r q : ℕ} (h : Erdos1052.IsUnitaryPerfect m)
    (hr : r.Prime) (hq : q.Prime) (s : stepRule m r q) : 5 ≤ q := by
  have nt : q≠2 := fun e => s.2.1 (e ▸ two_dvd_of_isUnitaryPerfect h)
  have exp := hr.factorization_pos_of_dvd h.2.ne' s.1
  have lower := Nat.pow_le_pow_right hr.pos (show 2 ≤ m.factorization r+1 by omega)
  have eq := s.2.2
  have three : q≠3 := by
    rintro rfl
    rcases old_prime_two_or_three hr s with rfl|rfl <;> norm_num at lower eq <;> omega
  have four : q≠4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ hq)
  have := hq.two_le
  omega

theorem exponent_odd {m r q : ℕ} (h : Erdos1052.IsUnitaryPerfect m)
    (hr : r.Prime) (hq : q.Prime) (s : stepRule m r q) : Odd (m.factorization r) := by
  rcases Nat.even_or_odd (m.factorization r) with even|odd
  · have odd : Odd (m.factorization r+1) := even.add_one
    have size := large_fresh h hr hq s
    have bal := s.2.2
    rcases old_prime_two_or_three hr s with rfl|rfl
    · have dv : 3∣2^(m.factorization 2+1)+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
      simp at bal
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
        (by simpa [bal,add_comm] using dv)
      omega
    · have dv : 4∣3^(m.factorization 3+1)+1 := by simpa using odd.nat_add_dvd_pow_add_pow 3 1
      norm_num at bal
      obtain ⟨a,ha⟩ := dv
      have two : 2∣q := ⟨a,by omega⟩
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp two
      omega
  · exact odd

/-- Each of 2 and 3 supplies at most one available step. -/
def remaining (m : ℕ) : ℕ := (m.factorization 2)%2 + (m.factorization 3)%2

private theorem drops {m r q : ℕ} (h : Erdos1052.IsUnitaryPerfect m)
    (hr : r.Prime) (hq : q.Prime) (s : stepRule m r q) :
    remaining (r*q*m)+1=remaining m := by
  obtain ⟨k,hk⟩ := exponent_odd h hr hq s
  have size := large_fresh h hr hq s
  have fac (p) : (r*q*m).factorization p =
      (if r=p then 1 else 0)+(if q=p then 1 else 0)+m.factorization p := by
    rw [Nat.factorization_mul (Nat.mul_ne_zero hr.ne_zero hq.ne_zero) h.2.ne',
      Nat.factorization_mul hr.ne_zero hq.ne_zero,hr.factorization,hq.factorization]
    simp only [Finsupp.add_apply,Finsupp.single_apply]
  have q2 : q≠2 := by omega
  have q3 : q≠3 := by omega
  rcases old_prime_two_or_three hr s with rfl|rfl <;>
    simp [remaining,fac,q2,q3,hk] <;> omega

theorem remaining_drops {m r q : ℕ} (h : Erdos1052.IsUnitaryPerfect m)
    (hr : r.Prime) (hq : q.Prime) (h' : Erdos1052.IsUnitaryPerfect (r*q*m)) :
    remaining (r*q*m)+1=remaining m := by
  rcases (pair_iff h hr hq).mp h' with forward|backward
  · exact drops h hr hq forward
  · rw [mul_comm r q]; exact drops h hq hr backward

/-- All members of a chain, including its starting number, must be unitary perfect. -/
inductive Chain : ℕ → ℕ → Prop
  | stop {m} (h : Erdos1052.IsUnitaryPerfect m) : Chain m 0
  | next {m r q k} (h : Erdos1052.IsUnitaryPerfect m) (hr : r.Prime) (hq : q.Prime)
      (tail : Chain (r*q*m) k) : Chain m (k+1)

private theorem start_perfect {m k : ℕ} (c : Chain m k) : Erdos1052.IsUnitaryPerfect m := by
  cases c <;> assumption

theorem chain_bound {m k : ℕ} (c : Chain m k) : k ≤ remaining m := by
  induction c with
  | stop => omega
  | next h hr hq tail ih =>
    have drop := remaining_drops h hr hq (start_perfect tail)
    omega

theorem at_most_two {m k : ℕ} (c : Chain m k) : k ≤ 2 := by
  have bound := chain_bound c
  unfold remaining at bound
  omega

end OMA.PrimePairSteps
#print axioms OMA.PrimePairSteps.exponent_odd
#print axioms OMA.PrimePairSteps.at_most_two
