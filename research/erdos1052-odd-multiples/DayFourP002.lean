import DayFourP001

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state2 : State := ⟨15607,[73, 1663, 5503, 8191, 15607],0,164251680846387421182598312544352337920,82164339540230068979507454626580944185⟩
private def stopAt (s : State) := decide (s ∈ [state1])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked1 a P C ha Q fit
theorem checked2 : impossible state2 := walk_sound dayPick stopAt saved 33 state2 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked2
