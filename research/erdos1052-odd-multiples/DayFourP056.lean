import DayFourP055

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state56 : State := ⟨5503,[31, 73, 103, 127, 5503],0,84916308603491013875466240,42480400674249879629373085⟩
private def stopAt (s : State) := decide (s ∈ [state55])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked55 a P C ha Q fit
theorem checked56 : impossible state56 := walk_sound dayPick stopAt saved 33 state56 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked56
