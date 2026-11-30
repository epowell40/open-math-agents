import NightCompressedCounting
/-! Count square-times-cube products along one scaled family. The elementary
telescoping proof is the one from NightProfileDensity. -/
namespace OMA.PerfectRecovery.FamilyCount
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

theorem shape_mem {a b L : ℕ} (ap : 0<a) (bp : 0<b) (bound : a^2*b^3 ≤ L) :
    a^2*b^3 ∈ inputProducts L := by
  have b3 : b≤b^3 := by simpa using Nat.pow_le_pow_right bp (show 1≤3 by decide)
  have bK := b3.trans ((Nat.le_mul_of_pos_left (b^3) (Nat.pow_pos ap)).trans bound)
  have al : a≤(L/b^3).sqrt := Nat.le_sqrt.mpr (by rw [←sq]; exact (Nat.le_div_iff_mul_le (Nat.pow_pos bp)).mpr bound)
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ap.ne'
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
  exact mem_biUnion.mpr ⟨y,mem_range.mpr (by omega),mem_image.mpr ⟨x,mem_range.mpr al,rfl⟩⟩


theorem input_card (K : ℕ) : ((inputProducts K).card : ℝ) ≤ 3*Real.sqrt K := by
  have bound : (inputProducts K).card ≤ ∑j∈range K,profileRow K j :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le.trans_eq (card_range _))
  have summed : ((inputProducts K).card : ℝ) ≤ ∑j∈range K,(profileRow K j : ℝ) := by exact_mod_cast bound
  apply summed.trans
  cases K with
  | zero => simp
  | succ k => exact (partial_rows (k+1) k).trans (sub_le_self _ (by positivity))

def inputs (K s : ℕ) := (inputProducts (K/s)).image (fun x=>s*x)

theorem lane_card (K s d : ℕ) (dp : 0 < d) (low : d ^ 2 ≤ s) :
    ((inputs K s).card : ℝ) ≤ 3*Real.sqrt K/d := by
  have cnt : (inputs K s).card ≤ (inputProducts (K/s)).card := card_image_le
  have base := (Nat.cast_le.mpr cnt : ((inputs K s).card:ℝ) ≤ _).trans (input_card (K/s))
  have natBound : (K/s)*d^2≤K := (Nat.mul_le_mul_left (K/s) low).trans (Nat.div_mul_le_self K s)
  have realBound : ((K/s : ℕ):ℝ)*(d:ℝ)^2 ≤ (K:ℝ) := by exact_mod_cast natBound
  have bound : Real.sqrt (K/s : ℕ)*(d:ℝ) ≤ Real.sqrt K := by
    apply Real.le_sqrt_of_sq_le
    rwa [mul_pow,Real.sq_sqrt (by positivity)]
  apply base.trans
  apply (le_div_iff₀ (by exact_mod_cast dp : (0:ℝ)<d)).mpr
  linarith

end OMA.PerfectRecovery.FamilyCount
#print axioms OMA.PerfectRecovery.FamilyCount.lane_card
