import DayFourP030
import DayFourP031
import DayFourP032
import DayFourP033

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state34 : State := ⟨9343,[31, 43, 103, 127, 8191, 9343],0,1180960725716867026831414394880,590761747273222002265112360035⟩
private def stopAt (s : State) := decide (s ∈ [state30,state31,state32,state33])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; intro a P C ha Q fit; exact @checked30 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked31 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked32 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked33 a P C ha Q fit
theorem checked34 : impossible state34 := walk_sound dayPick stopAt saved 33 state34 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked34
