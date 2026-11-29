import DayFourP014
import DayFourP017
import DayFourP019
import DayFourP020
import DayFourP021

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state22 : State := ⟨253951,[43, 103, 127, 8191, 9343, 131071, 253951],0,39309454634811367777618014818607531294720,19663866021203648613386312067540495963235⟩
private def stopAt (s : State) := decide (s ∈ [state14,state17,state19,state20,state21])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst s; intro a P C ha Q fit; exact @checked14 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked17 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked19 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked20 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked21 a P C ha Q fit
theorem checked22 : impossible state22 := walk_sound dayPick stopAt saved 33 state22 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked22
