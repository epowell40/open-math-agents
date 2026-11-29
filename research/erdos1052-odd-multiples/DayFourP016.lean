import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state16 : State := ⟨67108351,[43, 103, 127, 9343, 507901, 524221, 67108351],0,184100794487957252941294873075202449000119966196712828135874232320,92092487474479599848721694663150766072547087874301121089067659035⟩
theorem checked16 : impossible state16 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state16 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked16
