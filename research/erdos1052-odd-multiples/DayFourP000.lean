import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state0 : State := ⟨2096893,[73, 1663, 5503, 15607, 131071, 524287, 2096893],0,24814929120436498816101914524286890260175466015905348520509440,12413144815036740709296345611529047424359992157924147560484395⟩
theorem checked0 : impossible state0 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state0 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked0
