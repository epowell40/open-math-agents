import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state35 : State := ⟨67108351,[31, 50221, 2096893, 6697087, 67108351],0,28257197537344782100999868307682781136068986179622899696566816658756080762880,14135059166669241013186668611225420469159964889119466117902665466718780035315⟩
theorem checked35 : impossible state35 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state35 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked35
