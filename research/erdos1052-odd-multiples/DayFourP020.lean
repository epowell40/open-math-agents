import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state20 : State := ⟨699007,[103, 9343, 131071, 253951, 524221, 699007],0,3775559441293577302068982250469138729473393589482044784640,1888643956519266477309508192539474545459503296225735109495⟩
theorem checked20 : impossible state20 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state20 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked20
