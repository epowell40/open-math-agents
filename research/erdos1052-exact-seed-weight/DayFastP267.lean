import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate801 : State := ⟨524287,[127, 8191, 25111, 253951, 316391, 524287],0,1762699052279985546082749145764519140139404592414720,881753952969379161952048041157749720803315548575395⟩
theorem qchecked801 : QuickCertified qstate801 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate801 (by decide +kernel)

def qstate802 : State := ⟨301331,[127, 8191, 13183, 253951, 301331],0,3202049296301953144769692003137764588771082240,1601762116014069263713104874325312954475721985⟩
theorem qchecked802 : QuickCertified qstate802 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate802 (by decide +kernel)

def qstate803 : State := ⟨524287,[127, 8191, 13183, 25111, 507901, 524287],1,2829649213795257840990039118031084225628599557816320,1415475517530842045869216103340683650754050432651345⟩
theorem qchecked803 : QuickCertified qstate803 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate803 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked803
