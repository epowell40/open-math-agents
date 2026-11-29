import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state44 : State := ⟨566911,[31, 16381, 18541, 131071, 524287, 566911],0,1495621216333206030421553318607265782311690604380160,748152562352329594462156250809760120065410913810315⟩
theorem checked44 : impossible state44 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state44 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked44
