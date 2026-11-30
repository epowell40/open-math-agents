import NightRankDistribution
import Mathlib.Analysis.PSeries

/-! Sum reciprocal square roots over all unitary perfect numbers. -/
namespace OMA.PerfectRecovery.Sparse
open Finset Filter

noncomputable def weight (n : ℕ) : ℝ := 1/Real.sqrt (powerfulPart n)
noncomputable def shellSum (t : ℕ) := ∑n∈shell t,weight n
private def level (j : ℕ) := 10*(2*j+4)^2+j

private theorem growth (j : ℕ) : (j+10)^4≤10000*2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have step : (j+1+10)^4≤2*(j+10)^4 := by nlinarith [Nat.zero_le j,Nat.zero_le (j^2),Nat.zero_le (j^3),Nat.zero_le (j^4)]
    rw [pow_succ (2:ℕ) j]
    omega

theorem summable_shells : Summable shellSum := by
  have series := (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left (200000000:ℝ)
  apply series.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop 160] with t ht
  have ex : ∃ i, t<level i := ⟨t+1,by unfold level; omega⟩
  let i := Nat.find ex
  have upper : t<level i := Nat.find_spec ex
  have ip : i≠0 := by intro z; rw [z] at upper; norm_num [level] at upper; omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero ip
  have low : level j ≤ t := by
    by_contra! bad
    have first : i≤j := Nat.find_min' ex bad
    omega
  have gain := rank_shell_weight (j:=j) (t:=t) (by change level j ≤ t+1; omega)
  change shellSum t ≤ 8/(2^j:ℕ) at gain
  have scalar : t≤50*(j+10)^2 := by
    rw [hj] at upper; unfold level at upper
    nlinarith [Nat.zero_le j,Nat.zero_le (j^2)]
  have poly : t^2 ≤ 25000000*2^j := by
    calc
      _ ≤ (50*(j+10)^2)^2 := Nat.pow_le_pow_left scalar _
      _ = 2500*(j+10)^4 := by ring
      _ ≤ _ := by have := Nat.mul_le_mul_left 2500 (growth j); omega
  have rp : (t:ℝ)^2 ≤ 25000000*((2^j:ℕ):ℝ) := by exact_mod_cast poly
  have tp : 0<(t:ℝ) := by exact_mod_cast (by omega : 0<t)
  have positive : 0 ≤ shellSum t := Finset.sum_nonneg (fun n _ => show 0 ≤ weight n by unfold weight; positivity)
  rw [Real.norm_eq_abs,abs_of_nonneg positive]
  refine gain.trans ?_
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

end OMA.PerfectRecovery.Sparse
#print axioms OMA.PerfectRecovery.Sparse.summable_shells
