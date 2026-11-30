import NightRankTransfer

/-! Weight of the solutions in one geometric repeated-part interval. -/

namespace OMA.PerfectRecovery.Sparse
open Finset

noncomputable def shell (t : ℕ) := (solutionsThrough (4^(t+1))).filter
  fun n => 4^t ≤ powerfulPart n

private theorem sqrt_four (t : ℕ) : Real.sqrt ((4^t:ℕ):ℝ)=(2:ℝ)^t := by
  have identity : ((4^t:ℕ):ℝ)=((2:ℝ)^t)^2 := by push_cast; rw [←pow_mul,mul_comm,pow_mul]; norm_num
  rw [identity,Real.sqrt_sq (by positivity)]

/-- Bound the full reciprocal square-root weight in one geometric interval. -/
theorem shell_weight {j t : ℕ} (rb : RankBound (2*j+3) (2^((2*j+4)^2)))
    (large : (2*j+4)^2+j ≤ t+1) :
    ∑ n ∈ shell t, (1:ℝ)/Real.sqrt (powerfulPart n) ≤ 8/(2^j:ℕ) := by
  classical
  have cap : 2^(2*((2*j+4)^2+j)) ≤ 4^(t+1) := by
    rw [pow_mul]; exact Nat.pow_le_pow_right (by decide) large
  have bound := square_scale rb cap
  rw [sqrt_four,pow_succ (2:ℝ) t] at bound
  have mono : (shell t).card ≤ (solutionsThrough (4^(t+1))).card := card_le_card (filter_subset _ _)
  have scaled := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr mono : ((shell t).card:ℝ)≤_) (show 0≤((2^j:ℕ):ℝ) by positivity)
  have bound2 := scaled.trans bound
  have pos : 0<(2:ℝ)^t := by positivity
  have den : 0<((2^j:ℕ):ℝ) := by positivity
  calc
    _ ≤ ∑ _n ∈ shell t, (1:ℝ)/(2:ℝ)^t := by
      apply sum_le_sum
      intro n hn
      have h := Real.sqrt_le_sqrt (Nat.cast_le.mpr (mem_filter.mp hn).2)
      rw [sqrt_four] at h
      exact one_div_le_one_div_of_le pos h
    _ = ((shell t).card:ℝ)/(2:ℝ)^t := by simp [div_eq_mul_inv]
    _ ≤ 8/(2^j:ℕ) := by
      apply (div_le_div_iff₀ pos den).mpr
      linarith

end OMA.PerfectRecovery.Sparse
#print axioms OMA.PerfectRecovery.Sparse.shell_weight
