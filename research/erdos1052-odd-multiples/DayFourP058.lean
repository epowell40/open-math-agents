import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state58 : State := ⟨9343,[43, 103, 7873, 9343],0,1135117767858228878084784783360,567826545755350607231501600605⟩
theorem checked58 : impossible state58 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state58 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked58
