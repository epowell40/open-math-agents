import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate945 : State := ⟨210943,[31, 5503, 18541, 131071, 210943],1,43533620470310536206956263052102011453440,21776771256729202047240226019159763007705⟩
theorem qchecked945 : QuickCertified qstate945 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate945 (by decide +kernel)

def qstate946 : State := ⟨524287,[5503, 18541, 131071, 408703, 524287],1,44221799942705205163315827658429640050495979520,22121027006396310402732426638326540138634778535⟩
theorem qchecked946 : QuickCertified qstate946 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate946 (by decide +kernel)

def qstate947 : State := ⟨524287,[5503, 18541, 210943, 253951, 524287],1,44221799942705205163315827658429640050495979520,22121057927620762477403785046729376232412260135⟩
theorem qchecked947 : QuickCertified qstate947 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate947 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked947
