import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state6 : State := ⟨262111,[1663, 12553, 131071, 249727, 262111],0,1292860438311454186905718855714652384490525580056330240,646727670929759907750742365543952672339960624016185795⟩
theorem checked6 : impossible state6 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state6 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked6
