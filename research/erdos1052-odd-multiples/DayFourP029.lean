import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state29 : State := ⟨262111,[31, 43, 103, 127, 9343, 131071, 262111],0,40572548250219243128335327542743735992320,20295708962294732218826858891420419440835⟩
theorem checked29 : impossible state29 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state29 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked29
