import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state15 : State := ⟨67108351,[43, 103, 127, 9343, 262111, 507901, 524287, 67108351],0,184123972936088398102493993794330916255660572881989262636251873280,92104082019858963997792440840522080748152964227594300633557251145⟩
theorem checked15 : impossible state15 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state15 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked15
