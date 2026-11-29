import DayFourP053
import DayFourP056
import DayFourP057
import DayFourP058

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state59 : State := ⟨127,[31, 43, 73, 103, 127],0,15428108394529617346560,7719498577912026100195⟩
private def stopAt (s : State) := decide (s ∈ [state53,state56,state57,state58])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; intro a P C ha Q fit; exact @checked53 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked56 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked57 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked58 a P C ha Q fit
theorem checked59 : impossible state59 := walk_sound dayPick stopAt saved 33 state59 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked59
