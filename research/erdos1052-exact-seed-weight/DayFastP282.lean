import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate846 : State := ⟨33023,[31, 73, 103, 127, 16381, 33023],0,68375296452643542924061308207759360,34204476846507046812768703235502935⟩
theorem qchecked846 : QuickCertified qstate846 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate846 (by decide +kernel)

def qstate847 : State := ⟨28031,[31, 43, 103, 127, 16381, 28031],0,58039495826081146900656691850772480,29033876101033795512482800484340695⟩
theorem qchecked847 : QuickCertified qstate847 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate847 (by decide +kernel)

def qstate848 : State := ⟨131071,[31, 103, 127, 16381, 25111, 131071],1,6814920213904013494212574548195236904960,3409078868728468479836797646743565908945⟩
theorem qchecked848 : QuickCertified qstate848 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate848 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked848
