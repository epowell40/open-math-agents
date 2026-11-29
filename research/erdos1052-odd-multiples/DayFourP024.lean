import DayFourP023

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state24 : State := ⟨1048447,[43, 127, 9343, 131071, 210943, 253951, 524287, 1048447],0,4558070192089376696672018185888406859853176138820296376320,2280077428409118476790867822732594885989645068866579554845⟩
private def stopAt (s : State) := decide (s ∈ [state23])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked23 a P C ha Q fit
theorem checked24 : impossible state24 := walk_sound dayPick stopAt saved 33 state24 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked24
