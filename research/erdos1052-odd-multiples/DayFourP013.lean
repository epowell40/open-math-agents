import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state13 : State := ⟨4194271,[103, 9343, 253951, 262111, 524287, 699007, 4194271],0,15837716980110001410314898545165660047366025548370250375175864320,7922481899767584387517501503542786473652037849473263429002193315⟩
theorem checked13 : impossible state13 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state13 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked13
