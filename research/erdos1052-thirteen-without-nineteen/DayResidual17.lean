import DayResidualRecovery
import DayLow17Bound

/-! Solution of the normalized residual inequality for 17. -/
namespace OMA.ClosedResidualRecovery
set_option maxRecDepth 64000
set_option maxHeartbeats 2400000

theorem residual17 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H1_R1.H1 := by
  intro R props allow strict
  let G : Finset ℕ := {5,7,11,13,17,23,137,547}
  have same : insert 19 G=({5,7,11,13,17,19,23,137,547} : Finset ℕ) := by decide
  apply recover (G:=G) (s:=17) (K:=2145) (u:=32768) (w:=36465) (v:=14) (odd:=16079553) (D:=268102835) (scale:=17591030982) _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ allow strict
  · simpa only [same] using props
  · intro p hp
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · exact @OMA.Low17.bound

end OMA.ClosedResidualRecovery
#print axioms OMA.ClosedResidualRecovery.residual17
