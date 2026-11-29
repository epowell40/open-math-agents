import DayFourP012
import DayFourP013

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state14 : State := ⟨524287,[43, 103, 127, 9343, 131071, 253951, 262111, 524287],0,5401990803352283896048261844243504034072047722168320,2702235798595642024490997859580946210898851673907395⟩
private def stopAt (s : State) := decide (s ∈ [state12,state13])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; intro a P C ha Q fit; exact @checked12 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked13 a P C ha Q fit
theorem checked14 : impossible state14 := walk_sound dayPick stopAt saved 33 state14 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked14
