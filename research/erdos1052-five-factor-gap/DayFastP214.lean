import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate642 : State := ⟨524287,[31, 43, 8191, 9343, 131071, 156971, 524287],0,12739063149286420692208010368219791282363432960,6372465507916944899632760916064197997231037345⟩
theorem qchecked642 : QuickCertified qstate642 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate642 (by decide +kernel)

def qstate643 : State := ⟨156971,[31, 43, 8191, 9343, 131071, 156971],0,24297834681103555092254658447684843601920,12154536557108882920295107290595032867935⟩
private def qstop643 (s : State) := decide (s ∈ [qstate642])
private theorem qsaved643 (s : State) (h : qstop643 s=true) : QuickCertified s := by
  simp only [qstop643, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked642
theorem qchecked643 : QuickCertified qstate643 := quickReplay qstop643 qsaved643 44 qstate643 (by decide +kernel)

def qstate644 : State := ⟨524287,[31, 43, 103, 127, 9343, 131071, 262111, 524287],1,21271700177010946541268672206730027855941468160,10640776364714618270812077367606137447377059645⟩
theorem qchecked644 : QuickCertified qstate644 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate644 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked644
