import DayFourP004

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state5 : State := ⟨16381,[73, 1663, 1951, 5503, 16381],0,172396914122598586225866578427830599680,86239126418178302040963132840265422355⟩
private def stopAt (s : State) := decide (s ∈ [state4])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked4 a P C ha Q fit
theorem checked5 : impossible state5 := walk_sound dayPick stopAt saved 33 state5 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked5
