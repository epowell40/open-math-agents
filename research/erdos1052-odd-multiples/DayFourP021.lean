import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state21 : State := ⟨524287,[43, 103, 127, 8191, 9343, 131071, 507901, 524287],0,10467593750016144607536870830846982152336639231262720,5236210095503527817913030372166838329798206347803945⟩
theorem checked21 : impossible state21 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state21 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked21
