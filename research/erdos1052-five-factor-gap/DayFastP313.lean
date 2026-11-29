import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate939 : State := ⟨524287,[127, 5503, 28031, 63487, 131071, 210943, 524287],0,2190704791971120624062790108792071728138056955330560,1095854313861182448604651370399014271402190302804195⟩
theorem qchecked939 : QuickCertified qstate939 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate939 (by decide +kernel)

def qstate940 : State := ⟨1048573,[31, 103, 5503, 18541, 131071, 786431, 1048573],0,89225253175315564972300871043940205862036044607651840,44633069547685151443012978982565953284197519545668235⟩
theorem qchecked940 : QuickCertified qstate940 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate940 (by decide +kernel)

def qstate941 : State := ⟨1048573,[31, 103, 5503, 18541, 131071, 1048573],1,113455776437524878148779387212041480842636165120,56753954953053925192436436232251721109922573685⟩
theorem qchecked941 : QuickCertified qstate941 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate941 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked941
