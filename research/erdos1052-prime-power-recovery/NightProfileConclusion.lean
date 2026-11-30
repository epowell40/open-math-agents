import NightProfileWindows
import NightProfileMeaning

/-! Finite checked rows give a classification for all numbers, of any size, in the range. -/
namespace OMA.PerfectRecovery
open OMA.ProfileCheck

theorem five_from_rows {limit endB : ℕ} (all : rows limit 1 endB) (ceiling : limit < endB^3)
    {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (small : powerfulPart n≤limit) : oneOfFive n := by
  obtain ⟨a,b,ap,bp,shape⟩ := square_times_cube n
  have cap : a^2*b^3≤limit := shape ▸ small
  have below : b<endB := by
    by_contra! big
    have cube := Nat.pow_le_pow_left big 3
    have min := Nat.le_mul_of_pos_left (b^3) (Nat.pow_pos (n:=2) ap)
    omega
  obtain ⟨w,check⟩ := all b bp below a ap cap
  exact certifies_correct (Nat.mul_pos (Nat.pow_pos ap) (Nat.pow_pos bp)) perfect shape check

end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.five_from_rows
