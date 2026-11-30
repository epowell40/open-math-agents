import NightQuadWindows
import NightQuadShape

/-! Transfer the compressed enumeration to numbers of any size. -/
namespace OMA.PerfectRecovery
theorem quad_five_from_rows {limit endB : ℕ} (all : OMA.QuadProfiles.rows limit 1 endB) (ceiling : limit < endB^3)
    {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (high : 16 ≤ n.factorization 2) (not17 : n.factorization 2 ≠ 17) (small : powerfulPart n≤65536*limit) : oneOfFive n := by
  by_contra bad
  obtain ⟨a,b,ap,bp,shape⟩ := compressed_shape_16 perfect high not17
  rw [shape] at small
  have cap : a^2*b^3≤limit := Nat.le_of_mul_le_mul_left small (by decide : 0<65536)
  have below : b<endB := by
    by_contra! big
    have cube := Nat.pow_le_pow_left big 3
    have least := Nat.le_mul_of_pos_left (b^3) (Nat.pow_pos (n:=2) ap)
    omega
  obtain ⟨w,checked⟩ := all b bp below a ap cap
  exact bad (certifies_correct (by positivity) perfect shape checked)
end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.quad_five_from_rows
