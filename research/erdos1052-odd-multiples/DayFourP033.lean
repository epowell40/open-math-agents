import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state33 : State := ⟨253951,[43, 127, 8191, 9343, 210943, 253951],0,63263653552899545017103992598696495677440,31646625799076540573075270856735622982755⟩
theorem checked33 : impossible state33 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state33 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked33
