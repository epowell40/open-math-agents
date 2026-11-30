import NightLogCount

/-! Keep the binary length of the base in the exceptional size bound. The
result is an explicit estimate with a triple iterated logarithm in the numerator. -/
namespace OMA.PerfectRecovery.Sparse
open Finset
open scoped Classical

def height (j : ℕ) := 32*(2^j)^2*((4*j+6).log2+1)
def logWeight (K : ℕ) := (4*K.log2.log2+10).log2+1

private theorem sharp_cutoff (j : ℕ) : (2^j * exceptionBound j)^2 ≤ 2^(height j) := by
  let L := (4*j+6).log2+1
  have bits : 2*(2*j+3) ≤ 2^L := by dsimp [L]; simpa only [show 2*(2*j+3)=4*j+6 by omega] using (Nat.lt_log2_self (n:=4*j+6)).le
  have base := Nat.pow_le_pow_left bits (2^(2*j+3))
  rw [←pow_mul] at base
  have all := Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^j) base) 2
  apply all.trans
  rw [←pow_add,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have jp : j ≤ (2^j)^2 := by
    have d : 0<2^j := by positivity
    exact (Nat.lt_two_pow_self (n:=j)).le.trans (by nlinarith [Nat.mul_le_mul_left (2^j) d])
  have lp : 1≤L := by dsimp [L]; omega
  have jL : j ≤ (2^j)^2*L := jp.trans (Nat.le_mul_of_pos_right _ lp)
  have expand : 2^(2*j+3)=8*(2^j)^2 := by rw [pow_add,Nat.mul_comm 2 j,pow_mul]; ring
  rw [expand]
  change (j + L*(8*(2^j)^2))*2 ≤ 32*(2^j)^2*L
  nlinarith

private theorem pow_le_height (j : ℕ) : 2^j ≤ height j := by
  have pos : 0<2^j := by positivity
  have sq : 2^j ≤ (2^j)^2 := by nlinarith [Nat.mul_le_mul_left (2^j) pos]
  exact (sq.trans (Nat.le_mul_of_pos_left _ (by decide : 0<32))).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

/-- For all K, the square of the count times the binary logarithm is bounded
by 2048 K times an explicit, positive triple-logarithmic factor. -/
theorem iterated_count (K : ℕ) : ((solutionsThrough K).card:ℝ)^2*(K.log2:ℝ) ≤
    2048*(K:ℝ)*(logWeight K:ℝ) := by
  let C : ℝ := (solutionsThrough K).card
  let R := Real.sqrt K
  have cp : 0≤C := by dsimp [C]; positivity
  have rp : 0≤R := Real.sqrt_nonneg _
  have rsq : R^2=(K:ℝ) := Real.sq_sqrt (by positivity)
  have wp : 1 ≤ logWeight K := Nat.succ_pos _
  change C^2*(K.log2:ℝ) ≤ 2048*(K:ℝ)*(logWeight K:ℝ)
  by_cases low : K.log2 < height 0
  · have h96 : height 0 = 96 := by decide
    have cut : (K.log2:ℝ) ≤ 96 := by exact_mod_cast (low.le.trans h96.le)
    have crude : C ≤ 3*R := count_with_bounded_repeated_product K
    have ws : (1:ℝ) ≤ (logWeight K:ℝ) := by exact_mod_cast wp
    calc
      _ ≤ (3*R)^2*96 := mul_le_mul (pow_le_pow_left₀ cp crude 2) cut (by positivity) (by positivity)
      _ ≤ 2048*(K:ℝ)*(logWeight K:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left ws (show (0:ℝ)≤K by positivity)]
  · have ex : ∃ i, K.log2 < height i := ⟨K.log2,(Nat.lt_two_pow_self (n:=K.log2)).trans_le (pow_le_height _)⟩
    let i := Nat.find ex
    have above : K.log2 < height i := Nat.find_spec ex
    have ip : i≠0 := by rintro hi; rw [hi] at above; exact low above
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero ip
    have below : height j ≤ K.log2 := by
      apply Nat.le_of_not_gt
      intro bad
      have bound : i≤j := Nat.find_min' ex bad
      omega
    have kn : K≠0 := by intro z; simp [z,height] at low
    have lpos : K.log2≠0 := by intro z; simp [z,height] at low
    have atScale := (sharp_cutoff j).trans ((Nat.pow_le_pow_right (by decide) below).trans (Nat.log2_self_le kn))
    have bound := after_cutoff atScale
    let d : ℝ := ((2^j:ℕ):ℝ)
    have dp : 0<d := by dsimp [d]; positivity
    change C*d ≤ 4*R at bound
    have jl : j ≤ K.log2.log2 := (Nat.le_log2 lpos).mpr ((pow_le_height j).trans below)
    have mon : (4*(j+1)+6).log2 ≤ (4*K.log2.log2+10).log2 :=
      (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans (by omega : 4*(j+1)+6 ≤ 4*K.log2.log2+10))
    have weight : (4*(j+1)+6).log2+1 ≤ logWeight K := Nat.succ_le_succ mon
    have logbound : K.log2 ≤ 128*(2^j)^2*logWeight K := by
      calc
        _ ≤ height (j+1) := by simpa only [hj] using above.le
        _ = 128*(2^j)^2*((4*(j+1)+6).log2+1) := by unfold height; rw [pow_succ (a:=2) j]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ weight
    have lc : (K.log2:ℝ) ≤ 128*d^2*(logWeight K:ℝ) := by dsimp [d]; exact_mod_cast logbound
    have sq := pow_le_pow_left₀ (mul_nonneg cp dp.le) bound 2
    calc
      _ ≤ C^2*(128*d^2*(logWeight K:ℝ)) := mul_le_mul_of_nonneg_left lc (sq_nonneg C)
      _ = (128*(logWeight K:ℝ))*(C*d)^2 := by ring
      _ ≤ (128*(logWeight K:ℝ))*(4*R)^2 := mul_le_mul_of_nonneg_left sq (by positivity)
      _ = _ := by rw [mul_pow,rsq]; ring

theorem iterated_whole (K : ℕ) : ((((range (K+1)).filter Erdos1052.IsUnitaryPerfect).card:ℝ)^2)*(K.log2:ℝ) ≤
    2048*(K:ℝ)*(logWeight K:ℝ) := by
  have sub : ((range (K+1)).filter Erdos1052.IsUnitaryPerfect) ⊆ solutionsThrough K := by
    intro n hn
    obtain ⟨mem,h⟩ := mem_filter.mp hn
    exact mem_solutionsThrough.mpr ⟨h,(powerfulPart_le h.2).trans (by have := mem_range.mp mem; omega)⟩
  have bound : ((((range (K+1)).filter Erdos1052.IsUnitaryPerfect).card):ℝ) ≤ (solutionsThrough K).card := by exact_mod_cast card_le_card sub
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) bound 2) (by positivity)).trans (iterated_count K)

end OMA.PerfectRecovery.Sparse
#print axioms OMA.PerfectRecovery.Sparse.iterated_count
#print axioms OMA.PerfectRecovery.Sparse.iterated_whole
