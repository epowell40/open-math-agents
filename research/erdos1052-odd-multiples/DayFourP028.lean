import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state28 : State := ⟨262111,[31, 43, 127, 9343, 131071, 210943, 262111],0,8558535618094248022463567333176534645163950080,4281237735633337698435994095132897538108057405⟩
theorem checked28 : impossible state28 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state28 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked28
