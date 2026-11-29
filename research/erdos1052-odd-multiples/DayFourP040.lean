import DayFourP039

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state40 : State := ⟨131071,[31, 127, 8191, 13183, 25111, 131071],0,5484550610432823459144096132548284907520,2743537435226628409113515864539431620635⟩
private def stopAt (s : State) := decide (s ∈ [state39])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked39 a P C ha Q fit
theorem checked40 : impossible state40 := walk_sound dayPick stopAt saved 33 state40 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked40
