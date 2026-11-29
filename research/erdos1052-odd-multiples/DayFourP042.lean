import DayFourP041

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state42 : State := ⟨13183,[31, 43, 73, 127, 8191, 13183],0,1666287051353935667995009351680,833566532623663240486029780835⟩
private def stopAt (s : State) := decide (s ∈ [state41])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked41 a P C ha Q fit
theorem checked42 : impossible state42 := walk_sound dayPick stopAt saved 33 state42 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked42
