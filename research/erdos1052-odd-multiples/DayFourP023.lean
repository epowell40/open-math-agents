import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state23 : State := ⟨67108351,[43, 127, 9343, 210943, 1048447, 16777183, 32505727, 67108351],0,166815555961097738208554064049121178528100003451772100654184762222268426517217280,83445916316710556661721215388204172750586216969355953282986218190857398316499395⟩
theorem checked23 : impossible state23 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state23 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked23
