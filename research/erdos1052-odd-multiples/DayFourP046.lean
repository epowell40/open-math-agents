import DayFourP045

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state46 : State := ⟨1048573,[31, 43, 103, 16381, 18541, 131071, 1048573],0,2766336788241164731286777929388150383872097722040320,1383802002013489418716459137995809921446837542624545⟩
private def stopAt (s : State) := decide (s ∈ [state45])
private theorem saved (s : State) (h : stopAt s = true) : impossible s := by
  simp only [stopAt, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; intro a P C ha Q fit; exact @checked45 a P C ha Q fit
theorem checked46 : impossible state46 := walk_sound dayPick stopAt saved 33 state46 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked46
