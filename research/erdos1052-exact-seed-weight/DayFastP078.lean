import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate234 : State := ⟨5503,[13, 37, 127, 751, 3967, 5503],0,1580362766501454648520810168320,791094772870092441956344424285⟩
theorem qchecked234 : QuickCertified qstate234 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate234 (by decide +kernel)

def qstate235 : State := ⟨8191,[127, 3847, 5503, 6007, 7933, 8191],0,2374673557127584270770680916584429955726704640,1187907743707133483054389579524442113600910295⟩
theorem qchecked235 : QuickCertified qstate235 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate235 (by decide +kernel)

def qstate236 : State := ⟨6152191,[1117, 9397, 253951, 1048573, 2096893, 6152191],0,11761095637001208159471057765600822256575658037083723024655503463546880,5883237438341088866416939529224158704574265586725220168870766665902715⟩
theorem qchecked236 : QuickCertified qstate236 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate236 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked236
