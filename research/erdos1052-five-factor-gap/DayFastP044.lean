import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate132 : State := ⟨1048573,[73, 127, 991, 8263, 13183, 131071, 1048573],0,135534508426450132951030793766793961917156654149795840,67798306756347608943614875335114913364401682923333685⟩
theorem qchecked132 : QuickCertified qstate132 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate132 (by decide +kernel)

def qstate133 : State := ⟨18541,[103, 991, 8263, 18541],0,2645332931869673772474930528811745280,1323315430346532183443710091218549595⟩
theorem qchecked133 : QuickCertified qstate133 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate133 (by decide +kernel)

def qstate134 : State := ⟨52321,[73, 991, 8263, 52321],0,195289565686470716790597691208688740597760,97692359606159353658836122270303383335895⟩
theorem qchecked134 : QuickCertified qstate134 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate134 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked134
