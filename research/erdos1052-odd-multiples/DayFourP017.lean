import DayFourP015
import DayFourP016

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state17 : State := ⟨507901,[43, 103, 127, 9343, 131071, 262111, 507901],0,5233157983787978544942291807584694263292810787553280,2617780460592242759940647591641643148622295925760585⟩
private def stopAt (s : State) := decide (s ∈ [state15,state16])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; intro a P C ha Q fit; exact @checked15 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked16 a P C ha Q fit
theorem checked17 : impossible state17 := walk_sound dayPick stopAt saved 33 state17 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked17
