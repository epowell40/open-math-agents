import DayFiveP006

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def state21 : State := ⟨31231,[43, 607, 751, 8191, 26161, 31231],0,49970350170132373795222076982017906442240,24997581065692238588791418180151807228605⟩
private def stop21 (s : State) := decide (s ∈ [state20])
private theorem saved21 (s : State) (h : stop21 s=true) : Certified s := by
  simp only [stop21, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact checked20
theorem checked21 : Certified state21 := replay stop21 saved21 44 state21 (by decide +kernel)

def state22 : State := ⟨26161,[43, 61, 607, 751, 8191, 26161],0,1599972789771144140472018345991864320,800409242921848118497371783809413955⟩
private def stop22 (s : State) := decide (s ∈ [state21])
private theorem saved22 (s : State) (h : stop22 s=true) : Certified s := by
  simp only [stop22, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact checked21
theorem checked22 : Certified state22 := replay stop22 saved22 44 state22 (by decide +kernel)

def state23 : State := ⟨1048573,[43, 127, 751, 31231, 131071, 155383, 210943, 262111, 1048573],0,22967801606726576871245643571741813257184490234445236723568111445805629440,11489157827062397001304459287120287597350499689736619589580658643788791585⟩
theorem checked23 : Certified state23 := replay (fun _ => false) (by intro s h; contradiction) 44 state23 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.checked23
