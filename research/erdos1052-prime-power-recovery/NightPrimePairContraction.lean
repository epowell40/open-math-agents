import NightPrimePairNeighbors

/-! Removing a two-prime multiplier whenever its balance equation is satisfied. -/
namespace OMA.PrimePairSteps
open OMA.PerfectRecovery

private theorem balance_iff {m r q : ℕ} (hm : 0 < m) (hr : r.Prime) (hq : q.Prime)
    (s : stepRule m r q) :
    Erdos1052.IsUnitaryPerfect (r*q*m) ↔ Erdos1052.IsUnitaryPerfect m := by
  have no : ¬q∣r*m := by
    intro d
    rcases hq.dvd_mul.mp d with qr|qm
    · have id := (Nat.prime_dvd_prime_iff_eq hq hr).mp qr
      exact s.2.1 (id ▸ s.1)
    · exact s.2.1 qm
  obtain ⟨t,ht,before,after⟩ := old_prime hr hm s.1
  have gap : (r-1)*q+q=r*q := by
    rw [←Nat.succ_mul]; congr 1; have := hr.pos; omega
  have eq := s.2.2
  rw [pow_succ] at eq
  have coeff : (1+q)*(1+r^(m.factorization r+1))=r*q*(1+r^m.factorization r) := by
    rw [pow_succ]; nlinarith only [eq,gap]
  have factor : unitarySum (r*q*m)=r*q*unitarySum m := by
    have perm : r*q*m=q*(r*m) := by ring
    rw [perm,new_prime hq (Nat.mul_pos hr.pos hm) no,after,before,←mul_assoc,coeff,mul_assoc]
  have pp := Nat.mul_pos hr.pos hq.pos
  rw [perfect_iff (Nat.mul_pos pp hm),perfect_iff hm,factor,mul_left_comm 2 (r*q) m,
    Nat.mul_right_inj pp.ne']

theorem contract_pair {n r q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime)
    (hq : q.Prime) (ne : q≠r) (old : 2≤n.factorization r) (simple : n.factorization q=1)
    (balance : (r-1)*q=1+r^n.factorization r) :
    ∃ m<n, n=r*q*m ∧ Erdos1052.IsUnitaryPerfect m := by
  have rd := Nat.dvd_of_factorization_pos (by omega : n.factorization r≠0)
  have qd := Nat.dvd_of_factorization_pos (by omega : n.factorization q≠0)
  have cop := (Nat.coprime_primes hr hq).mpr ne.symm
  obtain ⟨m,prod⟩ := cop.mul_dvd_of_dvd_of_dvd rd qd
  have mp : 0 < m := by
    by_contra! bad
    have zero : m=0 := by omega
    have := h.2
    simp [zero] at prod
    omega
  have fac (p) : n.factorization p =
      (if r=p then 1 else 0)+(if q=p then 1 else 0)+m.factorization p := by
    rw [prod,Nat.factorization_mul (Nat.mul_ne_zero hr.ne_zero hq.ne_zero) mp.ne',
      Nat.factorization_mul hr.ne_zero hq.ne_zero,hr.factorization,hq.factorization]
    simp only [Finsupp.add_apply,Finsupp.single_apply]
  have rplus : n.factorization r = m.factorization r+1 := by simpa [ne,add_comm] using fac r
  have qplus : n.factorization q = m.factorization q+1 := by simpa [ne.symm,add_comm] using fac q
  have s : stepRule m r q := by
    refine ⟨Nat.dvd_of_factorization_pos (by omega),?_,?_⟩
    · intro d; have := hq.factorization_pos_of_dvd mp.ne' d; omega
    · simpa [←rplus] using balance
  refine ⟨m,?_,prod,(balance_iff mp hr hq s).mp (prod ▸ h)⟩
  rw [prod]
  have pp := Nat.mul_le_mul hr.two_le hq.two_le
  calc
    m = 1*m := by simp
    _ < r*q*m := Nat.mul_lt_mul_of_pos_right (by omega) mp

/-- In the smallest new example, a prime supplied by the pair equation must repeat. -/
theorem smallest_forces_repeat {n r q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (unknown : ¬Known n)
    (minimal : ∀m<n, Erdos1052.IsUnitaryPerfect m → Known m) (hr : r.Prime) (hq : q.Prime)
    (ne : q≠r) (odd : q≠2) (old : 2≤n.factorization r) (balance : (r-1)*q=1+r^n.factorization r) :
    2≤n.factorization q := by
  have rd := Nat.dvd_of_factorization_pos (by omega : n.factorization r≠0)
  have mem := Nat.mem_primeFactors.mpr ⟨hr,rd,h.2.ne'⟩
  have cd : q∣1+r^n.factorization r := by rw [←balance]; exact dvd_mul_left _ _
  have dv : q∣unitarySum n := cd.trans (Finset.dvd_prod_of_mem (fun p=>1+p^n.factorization p) mem)
  rw [(perfect_iff h.2).mp h] at dv
  have divides := (hq.dvd_mul.mp dv).resolve_left
    (fun d => odd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp d))
  have positive := hq.factorization_pos_of_dvd h.2.ne' divides
  by_contra! low
  obtain ⟨m,less,prod,pm⟩ := contract_pair h hr hq ne old (by omega) balance
  obtain ⟨_,is60|is90⟩ := known_neighbors pm h hr hq prod (Or.inl (minimal m less pm))
  · exact unknown (Or.inr (Or.inl is60))
  · exact unknown (Or.inr (Or.inr (Or.inl is90)))

end OMA.PrimePairSteps
#print axioms OMA.PrimePairSteps.contract_pair
#print axioms OMA.PrimePairSteps.smallest_forces_repeat
