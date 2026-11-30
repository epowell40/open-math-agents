import NightPowerfulRange

/-! Arrange the positive square-times-cube inputs in finite rows of the necessary length. -/
namespace OMA.PerfectRecovery

def rowLength (limit b : ℕ) := Nat.sqrt (limit / b^3)
def sweep (limit start count : ℕ) : Bool := (List.range count).all fun i =>
  scanRow limit (start+i) 1 (rowLength limit (start+i))

theorem swept_result {limit start count a b n : ℕ} (rows : sweep limit start count = true)
    (within : start≤b ∧ b<start+count) (aPos : 0<a) (bPos : 0<b) (cap : a^2*b^3≤limit)
    (perfect : Erdos1052.IsUnitaryPerfect n) (profile : powerfulPart n = a^2*b^3) : oneOfFour n := by
  have inRange : b-start ∈ List.range count := List.mem_range.mpr (by omega)
  have row := List.all_eq_true.mp rows (b-start) inRange
  have reindex : start+(b-start)=b := by omega
  simp only [reindex] at row
  have le : a≤rowLength limit b := Nat.le_sqrt.mpr (by
    rw [←sq]
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos bPos)).mpr cap)
  exact row_result row ⟨aPos,by omega⟩ cap perfect profile

theorem finite_classification {limit final : ℕ} (ceiling : limit<(final+1)^3)
    (rows : ∀b, 0<b → b≤final → scanRow limit b 1 (rowLength limit b)=true)
    {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n) (small : powerfulPart n≤limit) : oneOfFour n := by
  obtain ⟨a,b,ap,bp,shape⟩ := square_times_cube n
  have cap : a^2*b^3≤limit := shape ▸ small
  have blim : b≤final := by
    by_contra! larger
    have cube := Nat.pow_le_pow_left (by omega : final+1≤b) 3
    have lower := Nat.le_mul_of_pos_left (b^3) (Nat.pow_pos (n:=2) ap)
    omega
  have count : a≤rowLength limit b := Nat.le_sqrt.mpr (by
    rw [←sq]
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos bp)).mpr cap)
  exact row_result (rows b bp blim) ⟨ap,by omega⟩ cap perfect shape

end OMA.PerfectRecovery
#print axioms OMA.PerfectRecovery.finite_classification
