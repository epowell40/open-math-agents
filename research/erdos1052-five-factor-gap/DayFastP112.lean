import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate336 : State := ⟨335743,[37, 191, 13183, 131071, 262111, 335743],0,24154949788762180307660821821637248759795548160,12083026213210654662298705546060641543783704705⟩
theorem qchecked336 : QuickCertified qstate336 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate336 (by decide +kernel)

def qstate337 : State := ⟨3902167,[43, 61, 191, 131071, 524221, 1048573, 3902167],0,80907370635183979423594001275804977351615338343927214396177121280,40472196720951148843190356163004692859918163097426434184126233295⟩
theorem qchecked337 : QuickCertified qstate337 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate337 (by decide +kernel)

def qstate338 : State := ⟨4194271,[37, 43, 61, 191, 13183, 524221, 1048573, 4194271],0,86963841446286879433421743738115092422088020912082792278518661120,43501818608219611310760625655991108562565829154109977233647181335⟩
theorem qchecked338 : QuickCertified qstate338 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate338 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked338
