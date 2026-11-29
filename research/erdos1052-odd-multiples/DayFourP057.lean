import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state57 : State := ⟨6277,[31, 103, 127, 6277],0,96857664500856937701703680,48455292573553787830924015⟩
theorem checked57 : impossible state57 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state57 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked57
