import DayFiveExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def state0 : State := ⟨31,[7, 11, 19, 31],1,669072752640,390851473705⟩
theorem checked0 : Certified state0 := replay (fun _ => false) (by intro s h; contradiction) 44 state0 (by decide +kernel)

def state1 : State := ⟨31,[5, 11, 13, 31],1,468350926848,267424692535⟩
theorem checked1 : Certified state1 := replay (fun _ => false) (by intro s h; contradiction) 44 state1 (by decide +kernel)

def state2 : State := ⟨26161,[607, 751, 8191, 20983, 26161],0,33573829020557688643664832972293280890880,16794987144229139070430352139672933017765⟩
theorem checked2 : Certified state2 := replay (fun _ => false) (by intro s h; contradiction) 44 state2 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.checked2
