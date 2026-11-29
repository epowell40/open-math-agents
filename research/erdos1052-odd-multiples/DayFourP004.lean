import DayFourP003

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state4 : State := ⟨524287,[73, 1663, 5503, 16381, 131071, 249727, 524287],0,2958534041353127389379472033909068634391565097699901440,1479944914452966402506097618356015499451318341511336045⟩
private def stopAt (s : State) := decide (s ∈ [state3])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked3 a P C ha Q fit
theorem checked4 : impossible state4 := walk_sound dayPick stopAt saved 33 state4 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked4
