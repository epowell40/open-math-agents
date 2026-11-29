import DayFourP050

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state51 : State := ⟨26161,[31, 43, 73, 16381, 26161],0,54167711536884095505671388848455680,27096972376267172930043970727795545⟩
private def stopAt (s : State) := decide (s ∈ [state50])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked50 a P C ha Q fit
theorem checked51 : impossible state51 := walk_sound dayPick stopAt saved 33 state51 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked51
