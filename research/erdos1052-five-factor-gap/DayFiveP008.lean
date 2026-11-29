import DayFiveP007

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def state24 : State := ⟨210943,[43, 127, 751, 8191, 31231, 131071, 155383, 210943],0,159390899428871650570095853657739117655942628651051253760,79732464475022358128345444757283611805459837995686502485⟩
private def stop24 (s : State) := decide (s ∈ [state23])
private theorem saved24 (s : State) (h : stop24 s=true) : Certified s := by
  simp only [stop24, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact checked23
theorem checked24 : Certified state24 := replay stop24 saved24 44 state24 (by decide +kernel)

def state25 : State := ⟨190753,[43, 103, 8191, 31231, 131071, 155383, 190753],0,144135181041674486275258193969149952827962303671603036160,72101026324665620001878605233575519466049503786289127435⟩
theorem checked25 : Certified state25 := replay (fun _ => false) (by intro s h; contradiction) 44 state25 (by decide +kernel)

def state26 : State := ⟨155383,[43, 103, 127, 751, 8191, 31231, 131071, 155383],0,755607646716055685727472000425416781970298414039040,377981087189536311365370952140073914780105706260395⟩
private def stop26 (s : State) := decide (s ∈ [state24,state25])
private theorem saved26 (s : State) (h : stop26 s=true) : Certified s := by
  simp only [stop26, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact checked24
  · subst s; exact checked25
theorem checked26 : Certified state26 := replay stop26 saved26 44 state26 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.checked26
