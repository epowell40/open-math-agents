import DayFourP018

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state19 : State := ⟨524287,[43, 103, 127, 9343, 131071, 253951, 524221, 524287],0,2831842422914940968554211920513018171749317001010521047040,1416568752575606057720695388947383203623606923347408514295⟩
private def stopAt (s : State) := decide (s ∈ [state18])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked18 a P C ha Q fit
theorem checked19 : impossible state19 := walk_sound dayPick stopAt saved 33 state19 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked19
