import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state32 : State := ⟨253951,[43, 103, 127, 8191, 9343, 253951],0,299907338217249815197891348408565760,150024536481782000697227548943248285⟩
theorem checked32 : impossible state32 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state32 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked32
