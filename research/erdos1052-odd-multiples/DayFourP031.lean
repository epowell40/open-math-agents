import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state31 : State := ⟨524287,[43, 103, 127, 8191, 9343, 63487, 524287],0,39309454634811367777618014818607531294720,19663746243077865473078908811479274146915⟩
theorem checked31 : impossible state31 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state31 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked31
