import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state43 : State := ⟨524287,[103, 127, 16381, 25111, 63487, 131071, 524287],0,226841410687644733916089120412569017055759816458240,113472583671387164618699844079796852999927358538705⟩
theorem checked43 : impossible state43 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state43 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked43
