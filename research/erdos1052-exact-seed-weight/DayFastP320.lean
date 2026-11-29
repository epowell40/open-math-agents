import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate960 : State := ⟨131071,[31, 103, 127, 12553, 131071],1,159377145219482648039546945368227840,79725153094957494791651732829025945⟩
theorem qchecked960 : QuickCertified qstate960 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate960 (by decide +kernel)

def qstate961 : State := ⟨253951,[103, 127, 12553, 253951],1,308793218862747630576622206650941440,154468054364562342240730208846075545⟩
theorem qchecked961 : QuickCertified qstate961 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate961 (by decide +kernel)

def qstate962 : State := ⟨210943,[31, 127, 12553, 210943],1,256497593087604886688645865201991680,128308038920200645633552742240108185⟩
theorem qchecked962 : QuickCertified qstate962 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate962 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked962
