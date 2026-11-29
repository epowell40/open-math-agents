import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state25 : State := ⟨1048573,[43, 127, 8191, 9343, 131071, 210943, 253951, 1048573],0,4558617970180615615019690816568633193695523589712940892160,2280351442981127885876950046579545954527811228222920112855⟩
theorem checked25 : impossible state25 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state25 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked25
