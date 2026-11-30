import NightEffectiveCount

/-! An explicit logarithmic saving for the counting function by repeated part,
including small cutoffs. Here `Nat.log2` is the floor of the binary logarithm. -/
namespace OMA.PerfectRecovery.Sparse
open Finset
open scoped Classical

theorem logarithmic_count (K : ℕ) : ((solutionsThrough K).card:ℝ)^3 * (K.log2:ℝ) ≤
    131072*(Real.sqrt K)^3 := by
  let C : ℝ := (solutionsThrough K).card
  let R := Real.sqrt K
  change C^3*(K.log2:ℝ) ≤ 131072*R^3
  have cp : 0≤C := by dsimp [C]; positivity
  have rp : 0≤R := Real.sqrt_nonneg _
  by_cases low : K.log2.log2<8
  · have loglim : K.log2 < 256 := Nat.lt_log2_self.trans_le (show 2^(K.log2.log2+1)≤2^8 from Nat.pow_le_pow_right (by decide) (by omega))
    have first : C≤3*R := count_with_bounded_repeated_product K
    have cubed := pow_le_pow_left₀ cp first 3
    calc
      C^3*(K.log2:ℝ) ≤ (3*R)^3*256 := mul_le_mul cubed (by exact_mod_cast loglim.le) (by positivity) (by positivity)
      _ ≤ 131072*R^3 := by nlinarith [pow_nonneg rp 3]
  · let j := (K.log2.log2-8)/3
    have lower : 3*j+8 ≤ K.log2.log2 := by dsimp [j]; omega
    have upper : K.log2.log2+1 ≤ 3*j+11 := by dsimp [j]; omega
    have nz : K.log2≠0 := by intro bad; simp [bad] at low
    have kn : K≠0 := by intro bad; simp [bad] at nz
    have atScale : 2^(2^(3*j+8)) ≤ K := (Nat.pow_le_pow_right (by decide) ((Nat.pow_le_pow_right (by decide) lower).trans (Nat.log2_self_le nz))).trans (Nat.log2_self_le kn)
    have reach := after_cutoff ((cutoff_le j).trans atScale)
    let d : ℝ := ((2^j:ℕ):ℝ)
    have dpos : 0<d := by dsimp [d]; positivity
    change C*d ≤ 4*R at reach
    have logarithm : K.log2 ≤ 2048*(2^j)^3 := by
      calc
        _ ≤ 2^(3*j+11) := Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) upper)
        _ = _ := by rw [pow_add, Nat.mul_comm 3 j,pow_mul]; ring
    have logs : (K.log2:ℝ) ≤ 2048*d^3 := by dsimp [d]; exact_mod_cast logarithm
    have cubed := pow_le_pow_left₀ (mul_nonneg cp dpos.le) reach 3
    calc
      _ ≤ C^3*(2048*d^3) := mul_le_mul_of_nonneg_left logs (pow_nonneg cp _)
      _ = 2048*(C*d)^3 := by ring
      _ ≤ 2048*(4*R)^3 := mul_le_mul_of_nonneg_left cubed (by norm_num)
      _ = _ := by ring

theorem logarithmic_whole (K : ℕ) : ((((range (K+1)).filter Erdos1052.IsUnitaryPerfect).card:ℝ)^3) * (K.log2:ℝ) ≤
    131072*(Real.sqrt K)^3 := by
  have sub : ((range (K+1)).filter Erdos1052.IsUnitaryPerfect) ⊆ solutionsThrough K := by
    intro n hn
    obtain ⟨mem,h⟩ := mem_filter.mp hn
    exact mem_solutionsThrough.mpr ⟨h,(powerfulPart_le h.2).trans (by have := mem_range.mp mem; omega)⟩
  have bound : ((((range (K+1)).filter Erdos1052.IsUnitaryPerfect).card):ℝ) ≤ (solutionsThrough K).card := by exact_mod_cast card_le_card sub
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) bound 3) (by positivity)).trans (logarithmic_count K)

end OMA.PerfectRecovery.Sparse
#print axioms OMA.PerfectRecovery.Sparse.logarithmic_count
#print axioms OMA.PerfectRecovery.Sparse.logarithmic_whole
