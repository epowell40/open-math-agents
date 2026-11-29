import DayResidualRecovery
import DayClosed257Single

/-! Solution of the normalized residual inequality for 257. -/
namespace OMA.ClosedResidualRecovery
set_option maxRecDepth 64000
set_option maxHeartbeats 2400000

theorem residual257 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H1_R1.H2 := by
  intro R props allow strict
  let G : Finset ℕ := {5,7,11,13,23,43,137,257,547}
  have same : insert 19 G=({5,7,11,13,19,23,43,137,257,547} : Finset ℕ) := by decide
  apply recover (G:=G) (s:=257) (K:=585) (u:=131072) (w:=150345) (v:=16) (odd:=2535209523) (D:=174282613505) (scale:=2773519218162) _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ allow strict
  · simpa only [same] using props
  · intro p hp
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · exact @OMA.Closed257Single.bound

end OMA.ClosedResidualRecovery
#print axioms OMA.ClosedResidualRecovery.residual257
