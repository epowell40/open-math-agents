import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state37 : State := ⟨63487,[8191, 25111, 52321, 63487],0,275823237490918844289184896319431737270599680,137976526574230150289196920853828132420634165⟩
theorem checked37 : impossible state37 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state37 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked37
