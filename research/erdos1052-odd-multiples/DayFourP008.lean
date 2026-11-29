import DayFourP002
import DayFourP005
import DayFourP007

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state8 : State := ⟨1951,[43, 73, 1663, 1951],0,233396423792444051218759680,116795873622853143784400335⟩
private def stopAt (s : State) := decide (s ∈ [state2,state5,state7])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; intro a P C ha Q fit; exact @checked2 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked5 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked7 a P C ha Q fit
theorem checked8 : impossible state8 := walk_sound dayPick stopAt saved 33 state8 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked8
