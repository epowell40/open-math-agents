import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state48 : State := ⟨524287,[43, 16381, 18541, 210943, 253951, 524287],0,1078238551309985742862050066902912540736335086878720,539366186413248341227694047019486064639146393917195⟩
theorem checked48 : impossible state48 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state48 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked48
