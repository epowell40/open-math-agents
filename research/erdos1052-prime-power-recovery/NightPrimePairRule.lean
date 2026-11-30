import NightPrimePairSteps

/-! Classification of perfect-to-perfect multiplication by two primes. -/
namespace OMA.PrimePairSteps
open OMA.PerfectRecovery

/-- The first prime was present, the second is fresh, and they satisfy the balance equation. -/
def stepRule (m r q : ℕ) : Prop :=
  r ∣ m ∧ ¬q ∣ m ∧ (r-1)*q = 1+r^(m.factorization r+1)

private theorem mixed {m r q : ℕ} (h : Erdos1052.IsUnitaryPerfect m)
    (hr : r.Prime) (hq : q.Prime) (old : r ∣ m) (fresh : ¬q ∣ m) :
    Erdos1052.IsUnitaryPerfect (q*(r*m)) ↔ (r-1)*q=1+r^(m.factorization r+1) := by
  have no : ¬q ∣ r*m := by
    intro dv
    rcases hq.dvd_mul.mp dv with qr|qm
    · exact fresh (((Nat.dvd_prime hr).mp qr).elim (fun e => (hq.ne_one e).elim) (fun e => e ▸ old))
    · exact fresh qm
  have positive := Nat.mul_pos hr.pos h.2
  obtain ⟨t,ht,before,after⟩ := old_prime hr h.2 old
  have bal : 2*m=(1+r^m.factorization r)*t := ((perfect_iff h.2).mp h).symm.trans before
  have rhs : 2*(q*(r*m)) = (q*r*(1+r^m.factorization r))*t := by
    calc
      _ = q*r*(2*m) := by ring
      _ = _ := by rw [bal]; ring
  rw [perfect_iff (Nat.mul_pos hq.pos positive),new_prime hq positive no,after,rhs,←mul_assoc]
  rw [Nat.mul_left_inj ht.ne',pow_succ]
  have gap : (r-1)*q+q=r*q := by
    rw [←Nat.succ_mul]; congr 1; have := hr.pos; omega
  constructor <;> intro eq <;> nlinarith only [eq,gap]

theorem pair_iff {m r q : ℕ} (h : Erdos1052.IsUnitaryPerfect m)
    (hr : r.Prime) (hq : q.Prime) :
    Erdos1052.IsUnitaryPerfect (r*q*m) ↔ stepRule m r q ∨ stepRule m q r := by
  have perm : r*q*m=q*(r*m) := by ring
  have orig := (perfect_iff h.2).mp h
  have positive := Nat.mul_pos hr.pos h.2
  have pm := Nat.mul_pos hq.pos positive
  by_cases a : r∣m <;> by_cases b : q∣m
  · simp only [stepRule,a,b,not_true_eq_false,and_false,false_and,or_self,iff_false]
    rw [perm,perfect_iff pm]
    have u := old_lt hq positive (dvd_mul_of_dvd_right b r)
    have v := Nat.mul_lt_mul_of_pos_left (old_lt hr h.2 a) hq.pos
    rw [orig] at v
    exact (lt_of_lt_of_le (lt_trans u v) (by apply le_of_eq; ring)).ne
  · rw [perm,mixed h hr hq a b]
    simp [stepRule,a,b]
  · rw [mul_assoc,mixed h hq hr b a]
    simp [stepRule,a,b]
  · simp only [stepRule,a,b,false_and,or_self,iff_false]
    rw [perm,perfect_iff pm]
    by_cases eq : q=r
    · subst q
      have sq : r*(r*m)=r^2*m := by ring
      rw [sq,new_square hr h.2 a,orig,add_mul,one_mul]
      have pos : 0 < 2*m := Nat.mul_pos (by decide) h.2
      have id : 2*(r^2*m)=r^2*(2*m) := by ring
      omega
    · have no : ¬q∣r*m := by
        intro d
        exact (hq.dvd_mul.mp d).elim (fun qr => ((Nat.dvd_prime hr).mp qr).elim hq.ne_one eq) b
      have u := new_gt hq positive no
      have v := Nat.mul_lt_mul_of_pos_left (new_gt hr h.2 a) hq.pos
      rw [orig] at v
      exact (lt_of_le_of_lt (by apply le_of_eq; ring) (lt_trans v u)).ne'

theorem old_prime_two_or_three {m r q : ℕ} (pr : r.Prime) (rule : stepRule m r q) :
    r=2 ∨ r=3 := by
  have pos : 0 < r-1 := by have := pr.two_le; omega
  have step : r=(r-1)+1 := by have := pr.pos; omega
  have modr : Nat.ModEq (r-1) r 1 := by
    change r % (r-1) = 1 % (r-1)
    conv_lhs => lhs; rw [step]
    simp
  have dv : (r-1) ∣ 1+r^(m.factorization r+1) := ⟨q,rule.2.2.symm⟩
  have relation := (modr.pow (m.factorization r+1)).add_left 1
  simp only [one_pow] at relation
  have two : r-1 ∣ 2 := Nat.modEq_zero_iff_dvd.mp (relation.symm.trans (Nat.modEq_zero_iff_dvd.mpr dv))
  have bound := Nat.le_of_dvd (by decide : 0 < 2) two
  have := pr.two_le
  omega

end OMA.PrimePairSteps
#print axioms OMA.PrimePairSteps.pair_iff
#print axioms OMA.PrimePairSteps.old_prime_two_or_three
