import DayFourP035

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state36 : State := ⟨52321,[31, 8191, 50221, 52321],0,218189179581478802260134889474459751594065920,109145480824175222922389757937847159864171695⟩
private def stopAt (s : State) := decide (s ∈ [state35])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked35 a P C ha Q fit
theorem checked36 : impossible state36 := walk_sound dayPick stopAt saved 33 state36 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked36
