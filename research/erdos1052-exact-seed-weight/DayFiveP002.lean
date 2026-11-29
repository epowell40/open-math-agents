import DayFiveP001

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def state6 : State := ⟨26726911,[499711, 1048573, 2096893, 4194271, 6152191, 13393927, 26726911],0,30778063249520371801536142683593574036132810927942732112087914462810544146411674587512661686204518891520,15396069240879864188733462035200493032353889964148681572332595184631495063220734464033512288235558361205⟩
theorem checked6 : Certified state6 := replay (fun _ => false) (by intro s h; contradiction) 44 state6 (by decide +kernel)

def state7 : State := ⟨4194271,[127, 751, 13183, 52201, 499711, 1048573, 2096893, 4194271],0,13975091608415132567719607881285616025943115532670793528720566194885057250810920960,6990743224942138322119020314989819092693772363664441497513844792517907729663754915⟩
private def stop7 (s : State) := decide (s ∈ [state6])
private theorem saved7 (s : State) (h : stop7 s=true) : Certified s := by
  simp only [stop7, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact checked6
theorem checked7 : Certified state7 := replay stop7 saved7 44 state7 (by decide +kernel)

def state8 : State := ⟨524287,[127, 751, 8191, 13183, 52201, 131071, 499711, 524287],0,1445358612707012617598200201463742743886416274471109263360,723011892408517093856875299412964066199254306879867778155⟩
private def stop8 (s : State) := decide (s ∈ [state5,state7])
private theorem saved8 (s : State) (h : stop8 s=true) : Certified s := by
  simp only [stop8, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact checked5
  · subst s; exact checked7
theorem checked8 : Certified state8 := replay stop8 saved8 44 state8 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.checked8
