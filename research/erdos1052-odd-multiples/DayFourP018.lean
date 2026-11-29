import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state18 : State := ⟨67108351,[43, 103, 127, 9343, 253951, 524221, 16777183, 67108351],0,3188340713522834965832929491463998962853419788110910657810280850621726720,1594899297463466215846422395272123251163573901624825052151758641692555735⟩
theorem checked18 : impossible state18 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state18 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked18
