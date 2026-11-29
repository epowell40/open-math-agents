import DayFourP054

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state55 : State := ⟨131071,[31, 103, 5503, 18541, 131071],0,206375248740473946672843328334069760,103235334932797969343567816989232935⟩
private def stopAt (s : State) := decide (s ∈ [state54])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked54 a P C ha Q fit
theorem checked55 : impossible state55 := walk_sound dayPick stopAt saved 33 state55 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked55
