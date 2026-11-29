import DayFourP000

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state1 : State := ⟨131071,[73, 1663, 5503, 8191, 15607, 131071],0,21528796311897692069245526021813349635850240,10769362147877495371213021585360590935272135⟩
private def stopAt (s : State) := decide (s ∈ [state0])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked0 a P C ha Q fit
theorem checked1 : impossible state1 := walk_sound dayPick stopAt saved 33 state1 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked1
