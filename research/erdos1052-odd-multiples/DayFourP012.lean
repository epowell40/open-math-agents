import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state12 : State := ⟨8126431,[127, 9343, 131071, 262111, 524287, 566911, 8126431],0,24886819392052719982175947341977756425031339573035391328851066880,12449100678214946940834538546751078914629923076823205678876620195⟩
theorem checked12 : impossible state12 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state12 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked12
