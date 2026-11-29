import DayFourP044
import DayFourP046

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state47 : State := ⟨131071,[31, 43, 103, 16381, 18541, 131071],0,5031946902126800661424400974539506319360,2517133180880671183332167781779795926795⟩
private def stopAt (s : State) := decide (s ∈ [state44,state46])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; intro a P C ha Q fit; exact @checked44 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked46 a P C ha Q fit
theorem checked47 : impossible state47 := walk_sound dayPick stopAt saved 33 state47 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked47
