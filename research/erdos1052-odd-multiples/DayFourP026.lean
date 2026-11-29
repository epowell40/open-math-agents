import DayFourP024
import DayFourP025

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state26 : State := ⟨253951,[43, 127, 8191, 9343, 131071, 210943, 253951],0,8292093598485649164481854517896347081433415680,4147954890110761249453548826463194839972680605⟩
private def stopAt (s : State) := decide (s ∈ [state24,state25])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; intro a P C ha Q fit; exact @checked24 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked25 a P C ha Q fit
theorem checked26 : impossible state26 := walk_sound dayPick stopAt saved 33 state26 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked26
