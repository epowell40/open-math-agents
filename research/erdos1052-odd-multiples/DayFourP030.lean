import DayFourP022
import DayFourP026
import DayFourP027
import DayFourP028
import DayFourP029

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state30 : State := ⟨131071,[31, 43, 103, 127, 8191, 9343, 131071],0,154790884241161194940847147565711360,77431732976848481058890542142147485⟩
private def stopAt (s : State) := decide (s ∈ [state22,state26,state27,state28,state29])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst s; intro a P C ha Q fit; exact @checked22 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked26 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked27 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked28 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked29 a P C ha Q fit
theorem checked30 : impossible state30 := walk_sound dayPick stopAt saved 33 state30 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked30
