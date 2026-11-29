import DayFastP096
import DayFastP097
import DayFastP100

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate303 : State := ⟨3967,[37, 43, 47, 103, 3967],0,310230071500811765022720,155246768455735018267205⟩
private def qstop303 (s : State) := decide (s ∈ [qstate290,qstate292,qstate300,qstate301,qstate302])
private theorem qsaved303 (s : State) (h : qstop303 s=true) : QuickCertified s := by
  simp only [qstop303, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst s; exact qchecked290
  · subst s; exact qchecked292
  · subst s; exact qchecked300
  · subst s; exact qchecked301
  · subst s; exact qchecked302
theorem qchecked303 : QuickCertified qstate303 := quickReplay qstop303 qsaved303 44 qstate303 (by decide +kernel)

def qstate304 : State := ⟨524287,[43, 47, 2293, 8191, 13183, 131071, 524287],0,1331136600784297275976325104542435854254080,665872843479489217375197364888411641442295⟩
theorem qchecked304 : QuickCertified qstate304 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate304 (by decide +kernel)

def qstate305 : State := ⟨13183,[43, 47, 2293, 8191, 13183],0,19370586971989502140441983713280,9689817580345681273910032953335⟩
private def qstop305 (s : State) := decide (s ∈ [qstate304])
private theorem qsaved305 (s : State) (h : qstop305 s=true) : QuickCertified s := by
  simp only [qstop305, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked304
theorem qchecked305 : QuickCertified qstate305 := quickReplay qstop305 qsaved305 44 qstate305 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked305
