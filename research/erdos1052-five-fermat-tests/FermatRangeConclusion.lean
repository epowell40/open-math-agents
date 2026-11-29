import DayFinalFiveFermat
import VerifiedPublishedCoverage

/-! Precise historical trial hypotheses sufficient for the seven-copy family, either alone or after the direct scans. -/
namespace OMA.PublishedFermatCoverage
open Finset OMA.FiveTrials

def ClearOn (t floor : ℕ) : Prop :=
  ∀n k : ℕ, inside n k → Odd k → t+2≤n → n≤68 →
    let q:=k*2^n+1
    q.Prime → q%3=2 → floor<q → q≤2^69 → ¬q∣Nat.fermatNumber t

private theorem refute_hit {t q floor : ℕ} (checked : ClearOn t floor) (idx : t∈levels)
    (pr : q.Prime) (res : q%3=2) (lo : floor<q) (cap : q≤2^69) (hit : q∣Nat.fermatNumber t) : False := by
  obtain ⟨n,k,low,high,odd,eq,cov⟩ := factor_in_records idx pr cap hit
  subst q
  exact checked n k cov odd low high pr res lo cap hit

theorem excludes_from_recorded_trials (outcomes : ∀t∈levels,ClearOn t 0)
    {N : ℕ} (h : Erdos1052.IsUnitaryPerfect N)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣N ↔ p=3) : N.factorization 3≠7 := by
  intro seven
  obtain ⟨t,idx,_,z,zm,q,_,_,zr,_,_,cap,_,hit,_⟩ := OMA.Gap69.actual_two_factors h onlyThree seven
  have pr := Nat.prime_of_mem_primeFactors zm
  exact refute_hit (outcomes t idx) idx pr zr pr.pos cap hit

theorem excludes_after_direct_scans (c20 : Covered 20 64) (c24 : Covered 24 66)
    (c33 : Covered 33 69) (c34 : Covered 34 69) (c35 : Covered 35 69)
    (r20 : ClearOn 20 (2^64)) (r24 : ClearOn 24 (2^66))
    {N : ℕ} (h : Erdos1052.IsUnitaryPerfect N)
    (onlyThree : ∀p,p.Prime ∧ p≠2 ∧ p^2∣N ↔ p=3) : N.factorization 3≠7 := by
  intro seven
  obtain ⟨t,idx,_,q,pr,res,lo,cap,hit⟩ := OMA.Gap69.two_remaining_intervals h onlyThree seven c20 c24 c33 c34 c35
  simp only [Finset.mem_insert,Finset.mem_singleton] at idx
  rcases idx with rfl|rfl
  · exact refute_hit r20 (by decide) pr res (by simpa using lo) cap hit
  · exact refute_hit r24 (by decide) pr res (by simpa using lo) cap hit
end OMA.PublishedFermatCoverage
#print axioms OMA.PublishedFermatCoverage.excludes_from_recorded_trials
#print axioms OMA.PublishedFermatCoverage.excludes_after_direct_scans
