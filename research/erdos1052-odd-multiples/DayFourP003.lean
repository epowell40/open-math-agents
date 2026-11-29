import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state3 : State := ⟨33548287,[73, 1663, 5503, 131071, 249727, 1048573, 33548287],0,104074903830512587564955426241493302588540691590670536436050328289280,52061247567891706144190440276926339402974266011909756888597054036295⟩
theorem checked3 : impossible state3 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state3 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked3
