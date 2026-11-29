import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate549 : State := ⟨4194271,[43, 103, 127, 9343, 253951, 524221, 786431, 4194271],0,17816276074266442929089717310410966629889026974693600199515832320,8912215523892296300070502526079385066778641744247568799779615785⟩
theorem qchecked549 : QuickCertified qstate549 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate549 (by decide +kernel)

def qstate550 : State := ⟨528383,[103, 127, 9343, 131071, 253951, 524221, 528383],0,2853966191843963944871041701142026126216108540080915742720,1427635717063662565725707850277014648999979585568731921655⟩
theorem qchecked550 : QuickCertified qstate550 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate550 (by decide +kernel)

def qstate551 : State := ⟨8126431,[127, 9343, 131071, 524221, 566911, 8126431],1,24883686514550516079895476279270674569402272975265043093095710720,12447533520065379649450058138989517839859109429101499186869750185⟩
theorem qchecked551 : QuickCertified qstate551 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate551 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked551
