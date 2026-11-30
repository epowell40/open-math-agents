import NightProfileCounting
import Mathlib.Analysis.Real.Sqrt

/-! Counting unitary perfect numbers by their repeated prime powers. -/
namespace OMA.PerfectRecovery
open Finset

private theorem row_scale (K j : ℕ) : (profileRow K j : ℝ) *
    (((j:ℝ)+1) * Real.sqrt ((j:ℝ)+1)) ≤ Real.sqrt K := by
  have natural : (profileRow K j)^2*(j+1)^3 ≤ K :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos j))).mp (Nat.sqrt_le' _)
  have bound : (profileRow K j : ℝ)^2*((j:ℝ)+1)^3 ≤ (K:ℝ) := by exact_mod_cast natural
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ = (profileRow K j : ℝ)^2*((j:ℝ)+1)^3 := by ring
    _ ≤ _ := bound

private theorem telescope_weight {a b : ℝ} (ap : 0<a) (bp : 0<b)
    (step : b^2=a^2+1) : 1/(b^2*b) ≤ 2*(1/a-1/b) := by
  have ab : a≤b := (sq_le_sq₀ ap.le bp.le).mp (by linarith)
  have den : 1/a-1/b = 1/(a*b*(b+a)) := by
    field_simp [ap.ne',bp.ne',(add_pos bp ap).ne']
    nlinarith
  rw [den,show 2*(1/(a*b*(b+a)))=2/(a*b*(b+a)) by ring]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = (a*b)*(b+a) := by ring
    _ ≤ (b*b)*(b+b) := mul_le_mul (mul_le_mul_of_nonneg_right ab bp.le) (by linarith)
      (by positivity) (by positivity)
    _ = _ := by ring

private theorem next_row (K j : ℕ) : (profileRow K (j+1) : ℝ) ≤
    2*Real.sqrt K*(1/Real.sqrt ((j:ℝ)+1)-1/Real.sqrt ((j:ℝ)+1+1)) := by
  let a := Real.sqrt ((j:ℝ)+1)
  let b := Real.sqrt ((j:ℝ)+1+1)
  have ap : 0<a := by dsimp [a]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  have sq_a : a^2=(j:ℝ)+1 := Real.sq_sqrt (by positivity)
  have sq_b : b^2=(j:ℝ)+1+1 := Real.sq_sqrt (by positivity)
  have scale : (profileRow K (j+1) : ℝ)*(b^2*b)≤Real.sqrt K := by
    rw [sq_b]
    simpa [b,Nat.cast_add,Nat.cast_one] using row_scale K (j+1)
  have rst := (le_div_iff₀ (by positivity : 0<b^2*b)).mpr scale
  have wt := mul_le_mul_of_nonneg_left (telescope_weight ap bp (by linarith)) (Real.sqrt_nonneg K)
  calc
    _ ≤ Real.sqrt K/(b^2*b) := rst
    _ = Real.sqrt K*(1/(b^2*b)) := by ring
    _ ≤ _ := wt
    _ = _ := by dsimp [a,b]; ring

private theorem partial_rows (K t : ℕ) :
    ∑j ∈ range (t+1), (profileRow K j : ℝ) ≤
    3*Real.sqrt K - 2*Real.sqrt K*(1/Real.sqrt ((t:ℝ)+1)) := by
  induction t with
  | zero =>
    have first := row_scale K 0
    simp at first ⊢
    linarith
  | succ t ih =>
    rw [sum_range_succ]
    push_cast
    linarith [next_row K t]

theorem count_with_bounded_repeated_product (K : ℕ) :
    ((solutionsThrough K).card : ℝ) ≤ 3*Real.sqrt K := by
  have summed : ((solutionsThrough K).card : ℝ) ≤ ∑j∈range K,(profileRow K j : ℝ) := by
    exact_mod_cast profile_count_sum K
  apply summed.trans
  cases K with
  | zero => simp
  | succ k =>
    exact (partial_rows (k+1) k).trans (sub_le_self _ (by positivity))

theorem powerfulPart_le {n : ℕ} (pos : 0<n) : powerfulPart n≤n := by
  have sub : repeatedPrimes n ⊆ n.primeFactors := filter_subset _ _
  have split := prod_sdiff (f:=fun p=>p^n.factorization p) sub
  have product : (∏p∈n.primeFactors,p^n.factorization p)=n := Nat.prod_factorization_pow_eq_self pos.ne'
  exact Nat.le_of_dvd pos ⟨_,(split.trans product).symm.trans (Nat.mul_comm _ _)⟩

theorem count_through {X : ℕ} {S : Finset ℕ}
    (members : ∀n∈S,Erdos1052.IsUnitaryPerfect n ∧ n≤X) : (S.card : ℝ) ≤ 3*Real.sqrt X := by
  have sub : S⊆solutionsThrough X := fun n h => mem_solutionsThrough.mpr
    ⟨(members n h).1,(powerfulPart_le (members n h).1.2).trans (members n h).2⟩
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (count_with_bounded_repeated_product X)

end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.count_with_bounded_repeated_product
#print axioms OMA.PerfectRecovery.count_through
