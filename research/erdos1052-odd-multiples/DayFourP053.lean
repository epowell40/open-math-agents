import DayFourP011
import DayFourP034
import DayFourP038
import DayFourP042
import DayFourP052

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state53 : State := ⟨8191,[31, 43, 73, 103, 127, 8191],0,126387063967986625303019520,63230412851677405786697245⟩
private def stopAt (s : State) := decide (s ∈ [state11,state34,state38,state42,state52])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst s; intro a P C ha Q fit; exact @checked11 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked34 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked38 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked42 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked52 a P C ha Q fit
theorem checked53 : impossible state53 := walk_sound dayPick stopAt saved 33 state53 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked53
