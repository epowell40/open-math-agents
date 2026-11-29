import DayFourP036
import DayFourP037

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state38 : State := ⟨26161,[31, 8191, 25111, 26161],0,83033791485425064481651807884410880,41537883727516328639663887976660395⟩
private def stopAt (s : State) := decide (s ∈ [state36,state37])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; intro a P C ha Q fit; exact @checked36 a P C ha Q fit
  · subst s; intro a P C ha Q fit; exact @checked37 a P C ha Q fit
theorem checked38 : impossible state38 := walk_sound dayPick stopAt saved 33 state38 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked38
