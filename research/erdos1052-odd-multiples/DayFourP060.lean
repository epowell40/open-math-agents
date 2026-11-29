import DayFourP009
import DayFourP059

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state60 : State := ⟨31,[11, 13, 19, 31],0,9367018536960,5081069158165⟩
private def stopAt (s : State) := decide (s ∈ [state9,state59])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; intro a P C ha Q fit; exact @checked9 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked59 a P C ha Q fit
theorem checked60 : impossible state60 := walk_sound dayPick stopAt saved 33 state60 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked60
