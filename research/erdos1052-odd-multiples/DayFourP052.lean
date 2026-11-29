import DayFourP043
import DayFourP047
import DayFourP048
import DayFourP051

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state52 : State := ⟨16381,[31, 43, 73, 103, 127, 16381],0,2070472881923556895714065776640,1035777392923327584191887570345⟩
private def stopAt (s : State) := decide (s ∈ [state43,state47,state48,state51])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; intro a P C ha Q fit; exact @checked43 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked47 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked48 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked51 a P C ha Q fit
theorem checked52 : impossible state52 := walk_sound dayPick stopAt saved 33 state52 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked52
