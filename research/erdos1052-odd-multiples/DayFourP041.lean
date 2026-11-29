import DayFourP040

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state41 : State := ⟨25111,[31, 127, 8191, 13183, 25111],0,41843800433600032494690674839388160,20931689200712807631844693826547685⟩
private def stopAt (s : State) := decide (s ∈ [state40])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked40 a P C ha Q fit
theorem checked41 : impossible state41 := walk_sound dayPick stopAt saved 33 state41 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked41
