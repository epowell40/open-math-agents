import DayFourP008

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state9 : State := ⟨73,[13, 43, 61, 73],0,71855673111541186560,35997967529442213295⟩
private def stopAt (s : State) := decide (s ∈ [state8])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked8 a P C ha Q fit
theorem checked9 : impossible state9 := walk_sound dayPick stopAt saved 33 state9 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked9
