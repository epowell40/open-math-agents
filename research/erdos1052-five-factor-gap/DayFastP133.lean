import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate399 : State := ⟨242797,[1951, 5503, 16381, 131071, 242797],1,5486362749191938577330071602347430896088467374080,2744443394864595038325049495641807484036386897385⟩
theorem qchecked399 : QuickCertified qstate399 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate399 (by decide +kernel)

def qstate400 : State := ⟨1498361,[73, 1663, 5503, 16381, 131071, 524287, 1498361],0,4432954983269954661405404475672059897164214262919819721441280,2217491741964661191825438933537537739773376801505266987722245⟩
theorem qchecked400 : QuickCertified qstate400 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate400 (by decide +kernel)

def qstate401 : State := ⟨67108351,[5503, 16381, 249727, 1048573, 38273023, 54493183, 67108351],1,434197372853004058919211492495405296162271346944031264442317623869505054546245713920,217197954751504188630608148923046265667020596540467134109234781512769548815110143815⟩
theorem qchecked401 : QuickCertified qstate401 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate401 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked401
