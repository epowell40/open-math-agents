import NightPowerfulPart

/-! How the unitary-divisor sum changes when multiplying by a prime. -/
namespace OMA.PrimePairSteps
open Finset OMA.PerfectRecovery
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (prod_eq_two_mul sum_udiv_eq_prod sum_udiv_eq_sum_proper_add)

private theorem sigma_step {p e r : ℕ} (pr : p.Prime) (ep : 0 < e) (rp : 0 < r) (no : ¬p∣r) :
    unitarySum (p^e*r)=(1+p^e)*unitarySum r := by
  have pp : p^e ≠ 0 := pow_ne_zero _ pr.ne_zero
  have notmem : p ∉ r.primeFactors := fun h => no (Nat.dvd_of_mem_primeFactors h)
  have fp (q) : (p^e*r).factorization q = (if p=q then e else 0) + r.factorization q := by
    rw [Nat.factorization_mul pp rp.ne', Finsupp.add_apply,pr.factorization_pow,Finsupp.single_apply]
  have atp : (p^e*r).factorization p=e := by simp [fp,Nat.factorization_eq_zero_of_not_dvd no]
  unfold unitarySum
  rw [Nat.primeFactors_mul pp rp.ne',Nat.primeFactors_prime_pow ep.ne' pr,singleton_union,prod_insert notmem,atp]
  congr 1
  apply prod_congr rfl
  intro q hq
  have ne : p≠q := fun eq => notmem (eq ▸ hq)
  simp [fp,ne]

theorem perfect_iff {n : ℕ} (hn : 0 < n) :
    Erdos1052.IsUnitaryPerfect n ↔ unitarySum n = 2*n := by
  refine ⟨fun h => prod_eq_two_mul h, fun h => ?_⟩
  have hs : (∑ d ∈ Erdos1052.properUnitaryDivisors n, d) + n = 2*n := by
    rw [← sum_udiv_eq_sum_proper_add hn.ne', sum_udiv_eq_prod hn.ne']
    exact h
  exact ⟨by omega, hn⟩

theorem sum_pos (n : ℕ) : 0 < unitarySum n :=
  prod_pos fun _ _ => by positivity

theorem new_prime {m p : ℕ} (pr : p.Prime) (hm : 0 < m) (newp : ¬p∣m) :
    unitarySum (p*m) = (1+p)*unitarySum m := by
  simpa using sigma_step (e:=1) pr (by decide) hm newp

theorem new_square {m p : ℕ} (pr : p.Prime) (hm : 0 < m) (newp : ¬p∣m) :
    unitarySum (p^2*m) = (1+p^2)*unitarySum m :=
  sigma_step pr (by decide) hm newp

theorem old_prime {m p : ℕ} (pr : p.Prime) (hm : 0 < m) (old : p∣m) :
    ∃ t : ℕ, 0 < t ∧ unitarySum m = (1+p^m.factorization p)*t ∧
      unitarySum (p*m) = (1+p^(m.factorization p+1))*t := by
  let k := m / p^m.factorization p
  have decomp : p^m.factorization p*k=m := Nat.ordProj_mul_ordCompl_eq_self m p
  have kp : 0 < k := Nat.ordCompl_pos p hm.ne'
  have no : ¬p∣k := Nat.not_dvd_ordCompl pr hm.ne'
  have e := pr.factorization_pos_of_dvd hm.ne' old
  refine ⟨unitarySum k,sum_pos _,?_,?_⟩
  · exact (congrArg unitarySum decomp.symm).trans (sigma_step pr e kp no)
  · have id : p*m=p^(m.factorization p+1)*k := by
      rw [pow_succ]; calc
        p*m = p*(p^m.factorization p*k) := congrArg (p*·) decomp.symm
        _ = _ := by ring
    exact (congrArg unitarySum id).trans (sigma_step pr (by omega) kp no)

theorem old_lt {m p : ℕ} (pr : p.Prime) (hm : 0 < m) (old : p∣m) :
    unitarySum (p*m) < p*unitarySum m := by
  obtain ⟨t,ht,before,after⟩ := old_prime pr hm old
  rw [before,after,pow_succ,←mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ ht
  have hp := pr.one_lt
  nlinarith only [hp]

theorem new_gt {m p : ℕ} (pr : p.Prime) (hm : 0 < m) (newp : ¬p∣m) :
    p*unitarySum m < unitarySum (p*m) := by
  rw [new_prime pr hm newp,add_mul,one_mul]
  have h := sum_pos m
  omega

end OMA.PrimePairSteps
#print axioms OMA.PrimePairSteps.old_prime
#print axioms OMA.PrimePairSteps.perfect_iff
