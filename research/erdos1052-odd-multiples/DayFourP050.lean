import DayFourP049

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state50 : State := ⟨52321,[31, 43, 73, 16381, 52321],0,2834163003032849645047738407328898088960,1417740691698674754872830592448990709945⟩
private def stopAt (s : State) := decide (s ∈ [state49])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked49 a P C ha Q fit
theorem checked50 : impossible state50 := walk_sound dayPick stopAt saved 33 state50 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked50
