import DayFiveP001
import DayFiveP005

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def state18 : State := ⟨13183,[43, 61, 127, 607, 751, 8191, 13183],0,806285500357112007796922631051018240,403340661650499741835207072587420365⟩
private def stop18 (s : State) := decide (s ∈ [state3,state4,state16,state17])
private theorem saved18 (s : State) (h : stop18 s=true) : Certified s := by
  simp only [stop18, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact checked3
  · subst s; exact checked4
  · subst s; exact checked16
  · subst s; exact checked17
theorem checked18 : Certified state18 := replay stop18 saved18 44 state18 (by decide +kernel)

def state19 : State := ⟨15493,[43, 103, 607, 751, 8191, 15493],0,947556700738250413289253583548579840,474016299093620003053391729924668415⟩
theorem checked19 : Certified state19 := replay (fun _ => false) (by intro s h; contradiction) 44 state19 (by decide +kernel)

def state20 : State := ⟨208807,[751, 8191, 31231, 52321, 131071, 208807],0,71557274262794493888337723385581488731461645541604065280,35795273746257213186837610045315460045034925401244244885⟩
theorem checked20 : Certified state20 := replay (fun _ => false) (by intro s h; contradiction) 44 state20 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.checked20
