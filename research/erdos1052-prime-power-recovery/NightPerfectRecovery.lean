import NightDecode
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! A unitary perfect number is uniquely determined by its power of two and its repeated odd prime powers. -/
namespace OMA.PerfectRecovery
open Finset OMA.SquarefreeRecovery

def keep (n p : ℕ) : Prop := p = 2 ∨ n.factorization p ≠ 1
instance (n p : ℕ) : Decidable (keep n p) := by unfold keep; infer_instance
def fixed (n : ℕ) := n.primeFactors.filter (keep n)
def singles (n : ℕ) := n.primeFactors.filter fun p => ¬keep n p
def fixedProduct (n : ℕ) := ∏ p ∈ fixed n, p ^ n.factorization p
def fixedSigma (n : ℕ) := ∏ p ∈ fixed n, (1 + p ^ n.factorization p)

private theorem simple_facts {n p : ℕ} (member : p ∈ singles n) :
    (p.Prime ∧ 2<p) ∧ n.factorization p = 1 := by
  obtain ⟨mem,no⟩ := mem_filter.mp member
  have pr := Nat.prime_of_mem_primeFactors mem
  change ¬(p = 2 ∨ n.factorization p ≠ 1) at no
  have := pr.two_le
  exact ⟨⟨pr,by omega⟩,by omega⟩

private theorem product_eq {n : ℕ} (hn : n ≠ 0) : fixedProduct n * denominator (singles n) = n := by
  have split := prod_filter_mul_prod_filter_not (s:=n.primeFactors) (p:=keep n)
    (f:=fun p => p ^ n.factorization p)
  have simple : (∏ p ∈ singles n, p ^ n.factorization p) = denominator (singles n) :=
    prod_congr rfl (fun p h => by simp [(simple_facts h).2])
  change fixedProduct n * (∏ p ∈ singles n, p ^ n.factorization p) = _ at split
  rw [simple] at split
  exact split.trans (Nat.prod_factorization_pow_eq_self hn)

private theorem sigma_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    fixedSigma n * numerator (singles n) = 2*n := by
  have split := prod_filter_mul_prod_filter_not (s:=n.primeFactors) (p:=keep n)
    (f:=fun p => 1 + p ^ n.factorization p)
  have simple : (∏ p ∈ singles n, (1+p ^ n.factorization p)) = numerator (singles n) :=
    prod_congr rfl (fun p h => by simp [(simple_facts h).2, Nat.add_comm])
  change fixedSigma n * (∏ p ∈ singles n, (1+p ^ n.factorization p)) = _ at split
  rw [simple] at split
  exact split.trans (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)

theorem determined_by_prime_powers {m n : ℕ} (hm : Erdos1052.IsUnitaryPerfect m)
    (hn : Erdos1052.IsUnitaryPerfect n) (same : fixed m = fixed n)
    (exponents : ∀ p ∈ fixed m, m.factorization p = n.factorization p) : m=n := by
  have d : fixedProduct m = fixedProduct n :=
    prod_congr same (fun p h => by rw [exponents p (same.symm ▸ h)])
  have a : fixedSigma m = fixedSigma n :=
    prod_congr same (fun p h => by rw [exponents p (same.symm ▸ h)])
  have left := (sigma_eq hm).trans (congrArg (2 * ·) (product_eq hm.2.ne').symm)
  have right := (sigma_eq hn).trans (congrArg (2 * ·) (product_eq hn.2.ne').symm)
  rw [d, a] at left
  have positive : 0 < fixedSigma n := Finset.prod_pos (fun p _ => by positivity)
  have cross : numerator (singles m) * denominator (singles n) =
      numerator (singles n) * denominator (singles m) := by
    apply Nat.eq_of_mul_eq_mul_left positive
    calc
      fixedSigma n * (numerator (singles m) * denominator (singles n)) =
          (2*(fixedProduct n*denominator (singles m))) * denominator (singles n) := by rw [←Nat.mul_assoc,left]
      _ = (2*(fixedProduct n*denominator (singles n))) * denominator (singles m) := by ring
      _ = fixedSigma n * (numerator (singles n) * denominator (singles m)) := by
        rw [←right, Nat.mul_assoc]
  have rest := injective_ratio (singles m) (singles n) (fun _ h => (simple_facts h).1)
    (fun _ h => (simple_facts h).1) cross
  exact (product_eq hm.2.ne').symm.trans (by rw [d, rest, product_eq hn.2.ne'])

/-- The fixed prime powers give the input to the terminating decoder. -/
theorem recover_singles {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    recover (2 * fixedProduct n) (fixedSigma n) = some (singles n) := by
  have dpos : 0 < fixedProduct n := Finset.prod_pos (fun p h =>
    Nat.pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos)
  have spos : 0 < fixedSigma n := Finset.prod_pos (fun p _ => by positivity)
  apply (recover_iff _ _ _ (Nat.mul_pos (by decide) dpos) spos).mpr
  refine ⟨fun _ h => (simple_facts h).1,?_⟩
  unfold fits
  rw [Nat.mul_assoc,product_eq hn.2.ne',sigma_eq hn]

example : recover 128 65 = some ({3,5,7,13} : Finset ℕ) := by decide +kernel
example : recover 36 30 = some ({5} : Finset ℕ) := by decide +kernel
example : recover 72 50 = none := by decide +kernel

def validProfile (c u n : ℕ) : Prop :=
  fixedProduct n = c ∧ fixedSigma n = u ∧ 0<n ∧
    (∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n
instance (c u n : ℕ) : Decidable (validProfile c u n) := by unfold validProfile; infer_instance

private theorem matches_iff {c u n : ℕ} :
    validProfile c u n ↔ fixedProduct n = c ∧ fixedSigma n = u ∧ Erdos1052.IsUnitaryPerfect n := by
  constructor
  · rintro ⟨d,a,pos,eq⟩
    have add := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_sum_proper_add pos.ne'
    rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod pos.ne', eq] at add
    exact ⟨d,a,by exact ⟨by omega,pos⟩⟩
  · rintro ⟨d,a,h⟩
    exact ⟨d,a,h.2,OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h⟩

/-- Reconstruct the sole candidate and verify the original product formula and profile. -/
def completeTrial (c u : ℕ) : Option ℕ := do
  let s ← recover (2*c) u
  let n := c * denominator s
  if validProfile c u n then some n else none

theorem completeTrial_iff {c u n : ℕ} :
    completeTrial c u = some n ↔ fixedProduct n = c ∧ fixedSigma n = u ∧ Erdos1052.IsUnitaryPerfect n := by
  constructor
  · intro found
    unfold completeTrial at found
    cases step : recover (2*c) u with
    | none => simp [step] at found
    | some s =>
      rw [step] at found
      change (if validProfile c u (c * denominator s) then some (c * denominator s) else none) = some n at found
      split at found
      · rename_i valid
        cases found
        exact matches_iff.mp valid
      · contradiction
  · rintro ⟨d,a,perfect⟩
    have step := recover_singles perfect
    rw [d,a] at step
    have value : c * denominator (singles n) = n := d ▸ product_eq perfect.2.ne'
    have valid : validProfile c u n := matches_iff.mpr ⟨d,a,perfect⟩
    simp [completeTrial,step,value,valid]

example : completeTrial 64 65 = some 87360 := by decide +kernel
example : completeTrial 18 30 = some 90 := by decide +kernel
example : completeTrial 36 50 = none := by decide +kernel

end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.determined_by_prime_powers
#print axioms OMA.PerfectRecovery.recover_singles
#print axioms OMA.PerfectRecovery.completeTrial_iff
