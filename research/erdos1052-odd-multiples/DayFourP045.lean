import DayFourCore

namespace OMA.FourFactorGap.Search
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000
def state45 : State := ⟨4746493,[31, 43, 103, 16381, 131071, 1048573, 4746493],0,31161697834999327346322208677667043151220002578784264027730083840,15587976409342208797294947838574875971385114265623772946239764195⟩
theorem checked45 : impossible state45 := walk_sound dayPick (fun _ => false) (by intro s bad; contradiction) 33 state45 (by decide +kernel)
end OMA.FourFactorGap.Search
#print axioms OMA.FourFactorGap.Search.checked45
