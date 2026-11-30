import NightPrimePairChains

/-! The five known examples are closed under two-prime multiplication and division. -/
namespace OMA.PrimePairSteps

def Known (n : ℕ) : Prop :=
  n=6 ∨ n=60 ∨ n=90 ∨ n=87360 ∨ n=146361946186458562560000

private theorem factor_block {p e k n : ℕ} (pr : p.Prime) (nz : k≠0)
    (no : ¬p∣k) (eq : n=p^e*k) : n.factorization p=e := by
  rw [eq,Nat.factorization_mul (pow_ne_zero _ pr.ne_zero) nz,Finsupp.add_apply,
    pr.factorization_pow,Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd no,Nat.add_zero]

private theorem table {n : ℕ} (h : Known n) :
    (n=6 ∧ n.factorization 2=1 ∧ n.factorization 3=1) ∨
    (n=60 ∧ n.factorization 2=2 ∧ n.factorization 3=1 ∧ 5∣n) ∨
    (n=90 ∧ n.factorization 2=1 ∧ n.factorization 3=2 ∧ 5∣n) ∨
    (n=87360 ∧ n.factorization 2=6 ∧ n.factorization 3=1 ∧ 5∣n) ∨
    (n=146361946186458562560000 ∧ n.factorization 2=18 ∧ n.factorization 3=1 ∧ 5∣n) := by
  rcases h with rfl|rfl|rfl|rfl|rfl
  · left; exact ⟨rfl,factor_block (k:=3) Nat.prime_two (by decide) (by decide) (by decide),
      factor_block (k:=2) Nat.prime_three (by decide) (by decide) (by decide)⟩
  · right; left; exact ⟨rfl,factor_block (k:=15) Nat.prime_two (by decide) (by decide) (by decide),
      factor_block (k:=20) Nat.prime_three (by decide) (by decide) (by decide),by decide⟩
  · right; right; left; exact ⟨rfl,factor_block (k:=45) Nat.prime_two (by decide) (by decide) (by decide),
      factor_block (k:=10) Nat.prime_three (by decide) (by decide) (by decide),by decide⟩
  · right; right; right; left; exact ⟨rfl,factor_block (k:=1365) Nat.prime_two (by decide) (by decide) (by decide),
      factor_block (k:=29120) Nat.prime_three (by decide) (by decide) (by decide),by decide⟩
  · right; right; right; right; exact ⟨rfl,
      factor_block (k:=558326515909036875) Nat.prime_two (by decide) (by decide) (by decide),
      factor_block (k:=48787315395486187520000) Nat.prime_three (by decide) (by decide) (by decide),by decide⟩

private theorem outgoing {m r q : ℕ} (h : Erdos1052.IsUnitaryPerfect m)
    (hr : r.Prime) (hq : q.Prime) (s : stepRule m r q) (known : Known m) :
    m=6 ∧ (r*q*m=60 ∨ r*q*m=90) := by
  have eq := s.2.2
  have fresh := s.2.1
  obtain ⟨k,hk⟩ := exponent_odd h hr hq s
  rcases old_prime_two_or_three hr s with rfl|rfl <;>
    rcases table known with ⟨hn,a,b⟩|⟨hn,a,b,f⟩|⟨hn,a,b,f⟩|⟨hn,a,b,f⟩|⟨hn,a,b,f⟩ <;>
    simp only [a,b] at eq hk <;> norm_num at eq <;>
    try omega
  all_goals
    have five : q=5 := by omega
    first | exact (fresh (five ▸ f)).elim | (rw [hn,five]; decide)

private theorem incoming {m n r q : ℕ} (h : Erdos1052.IsUnitaryPerfect m)
    (hr : r.Prime) (hq : q.Prime) (s : stepRule m r q) (known : Known n) (prod : n=r*q*m) :
    m=6 ∧ (n=60 ∨ n=90) := by
  have ne : q≠r := fun id => s.2.1 (id ▸ s.1)
  have exp := hr.factorization_pos_of_dvd h.2.ne' s.1
  have inc : n.factorization r=m.factorization r+1 := by
    rw [prod,Nat.factorization_mul (Nat.mul_ne_zero hr.ne_zero hq.ne_zero) h.2.ne',
      Nat.factorization_mul hr.ne_zero hq.ne_zero,hr.factorization,hq.factorization]
    simp [Finsupp.add_apply,ne,add_comm]
  have bal := s.2.2
  rw [←inc] at bal
  have reject65 : q≠65 := fun e => (by decide : ¬Nat.Prime 65) (e ▸ hq)
  have rejectBig : q≠262145 := by
    rintro rfl
    have dv : 5∣262145 := by decide
    rcases (Nat.dvd_prime hq).mp dv with bad|bad <;> omega
  rcases old_prime_two_or_three hr s with rfl|rfl <;>
    rcases table known with ⟨hn,a,b⟩|⟨hn,a,b,_⟩|⟨hn,a,b,_⟩|⟨hn,a,b,_⟩|⟨hn,a,b,_⟩ <;>
    simp only [a,b] at bal inc <;> norm_num at bal <;>
    try omega
  all_goals
    have five : q=5 := by omega
    rw [five,hn] at prod
    omega

theorem known_neighbors {m n r q : ℕ} (h : Erdos1052.IsUnitaryPerfect m)
    (h' : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime) (hq : q.Prime)
    (prod : n=r*q*m) (known : Known m ∨ Known n) :
    m=6 ∧ (n=60 ∨ n=90) := by
  have larger : Erdos1052.IsUnitaryPerfect (r*q*m) := prod ▸ h'
  rcases (pair_iff h hr hq).mp larger with s|s
  · rcases known with small|big
    · simpa [prod] using outgoing h hr hq s small
    · exact incoming h hr hq s big prod
  · have swapped : n=q*r*m := by rw [prod,mul_comm r q]
    rcases known with small|big
    · simpa [swapped] using outgoing h hq hr s small
    · exact incoming h hq hr s big swapped

end OMA.PrimePairSteps
#print axioms OMA.PrimePairSteps.known_neighbors
