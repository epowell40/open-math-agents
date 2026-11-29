import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state39 : State := ⟨1048447,[31, 127, 13183, 25111, 131071, 524287, 1048447],0,3014795522687407431400926374515433387966872399380480,1508087225097243459015826808248986753308860907183515⟩
theorem checked39 : impossible state39 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state39 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked39
