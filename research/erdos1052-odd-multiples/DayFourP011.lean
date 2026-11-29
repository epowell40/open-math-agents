import DayFourP010

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state11 : State := ⟨10663,[73, 103, 127, 8191, 10663],0,1347791650154609372231400161280,674225892237436177903552723435⟩
private def stopAt (s : State) := decide (s ∈ [state10])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked10 a P C ha Q fit
theorem checked11 : impossible state11 := walk_sound dayPick stopAt saved 33 state11 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked11
