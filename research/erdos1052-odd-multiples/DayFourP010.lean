import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state10 : State := ⟨131071,[73, 103, 127, 8191, 85303, 131071],0,15069612464509917316884379645749378416640,7538350816285705026463728473515699937155⟩
theorem checked10 : impossible state10 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state10 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked10
