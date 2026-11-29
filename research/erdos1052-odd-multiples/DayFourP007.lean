import DayFourP006

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state7 : State := ⟨131071,[1663, 1951, 8191, 12553, 131071],0,19751382653995692028250244624634271854755840,9880312838285322512812081419307901440011235⟩
private def stopAt (s : State) := decide (s ∈ [state6])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked6 a P C ha Q fit
theorem checked7 : impossible state7 := walk_sound dayPick stopAt saved 33 state7 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked7
