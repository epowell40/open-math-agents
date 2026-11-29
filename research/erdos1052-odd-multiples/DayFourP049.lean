import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state49 : State := ⟨131071,[31, 43, 73, 16381, 52321, 131071],0,371479413133521668675697168525413330316165120,185824690201636998795936778582881661343201095⟩
theorem checked49 : impossible state49 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state49 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked49
