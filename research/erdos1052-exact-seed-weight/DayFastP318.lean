import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate954 : State := ⟨4127,[31, 73, 103, 127, 4127],0,63687231452618260406599680,31858370631042931715504765⟩
theorem qchecked954 : QuickCertified qstate954 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate954 (by decide +kernel)

def qstate955 : State := ⟨18541,[10663, 13183, 18541],1,40219492750752765608300094444011520,20119440844671621527598866034547855⟩
theorem qchecked955 : QuickCertified qstate955 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate955 (by decide +kernel)

def qstate956 : State := ⟨10663,[103, 127, 9343, 10663],1,1537324850957601315201440808960,769050483600826054224501659755⟩
theorem qchecked956 : QuickCertified qstate956 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate956 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked956
