import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state54 : State := ⟨253951,[103, 5503, 18541, 131071, 253951],0,52409407168140839705461908917093683691520,26216716541518977112768390692232693076185⟩
theorem checked54 : impossible state54 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state54 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked54
