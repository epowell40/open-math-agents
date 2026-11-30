import NightPowerfulTrace
import NightPowerfulSweep

/-! Connect the lightweight numerical witness checker to actual unitary perfect numbers. -/
namespace OMA.PerfectRecovery
open Finset OMA.ProfileCheck

def oneOfFive (n : ℕ) := oneOfFour n ∨ n=146361946186458562560000

private theorem sigma_step {p e r : ℕ} (pr : p.Prime) (ep : 0<e) (rp : 0<r) (no : ¬p∣r) :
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

theorem sum_valid {f : List (ℕ×ℕ)} {c : ℕ} (good : factorsValid c f=true) :
    unitarySum c=factorSum f := by
  induction f generalizing c with
  | nil =>
    have eq : c=1 := by simpa [factorsValid] using good
    simp [eq,unitarySum,factorSum]
  | cons v rest ih =>
    obtain ⟨p,e⟩ := v
    simp only [factorsValid,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨⟨isPrime,ep,rp,eq,no⟩,tail⟩ := good
    have pr := primeTest_sound isPrime
    exact (congrArg unitarySum eq.symm).trans ((sigma_step pr ep rp no).trans
      (congrArg ((1+p^e)*·) (ih tail)))

private theorem known_correct {n k : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (profile : powerfulPart n=k) (recognised : known k=true) : oneOfFive n := by
  have solve {v} (found : fromPowerfulPart k=some v) : n=v :=
    Option.some.inj ((fromPowerfulPart_iff.mpr ⟨perfect,profile⟩).symm.trans found)
  rcases (of_decide_eq_true recognised) with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact Or.inl (Or.inl (solve (v:=6) (by decide +kernel)))
    | exact Or.inl (Or.inr (Or.inl (solve (v:=60) (by decide +kernel))))
    | exact Or.inl (Or.inr (Or.inr (Or.inl (solve (v:=90) (by decide +kernel)))))
    | exact Or.inl (Or.inr (Or.inr (Or.inr (solve (v:=87360) (by decide +kernel)))))
    | exact Or.inr (solve (v:=146361946186458562560000) (by decide +kernel))

theorem certifies_correct {k n : ℕ} {w : Witness} (positive : 0<k)
    (perfect : Erdos1052.IsUnitaryPerfect n) (profile : powerfulPart n=k)
    (accept : certifies k w=true) : oneOfFive n := by
  have binary : withTwo k = if k%2=0 then k else 2*k := by
    simp [withTwo,Nat.mem_primeFactors,positive.ne',Nat.dvd_iff_mod_eq_zero,Nat.prime_two]
  rcases Bool.or_eq_true_iff.mp accept with yes | tail
  · exact known_correct perfect profile yes
  · obtain ⟨f,proof⟩ := Bool.and_eq_true_iff.mp tail
    apply False.elim (trial_excludes (w:=w.2) perfect profile _)
    simpa only [binary,sum_valid f] using proof

theorem chunk_correct {b first a n : ℕ} {ws : List Witness}
    (accepted : chunk b first ws=true) (bounds : first≤a ∧ a<first+ws.length)
    (ap : 0<a) (bp : 0<b) (perfect : Erdos1052.IsUnitaryPerfect n)
    (profile : powerfulPart n=a^2*b^3) : oneOfFive n := by
  induction ws generalizing first with
  | nil => simp at bounds; omega
  | cons row tail ih =>
    obtain ⟨this,more⟩ := Bool.and_eq_true_iff.mp accepted
    by_cases eq : first=a
    · subst first
      exact certifies_correct (Nat.mul_pos (Nat.pow_pos ap) (Nat.pow_pos bp)) perfect profile this
    · apply ih more
      simp only [List.length_cons] at bounds
      omega

end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.sum_valid
#print axioms OMA.PerfectRecovery.chunk_correct
