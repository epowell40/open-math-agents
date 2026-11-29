import DayFastP104
import DayFastP108
import DayFastP109

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate330 : State := ⟨487,[13, 37, 127, 257, 487],0,15648720722050562685665280,7838282760112563872208095⟩
private def qstop330 (s : State) := decide (s ∈ [qstate329])
private theorem qsaved330 (s : State) (h : qstop330 s=true) : QuickCertified s := by
  simp only [qstop330, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked329
theorem qchecked330 : QuickCertified qstate330 := quickReplay qstop330 qsaved330 44 qstate330 (by decide +kernel)

def qstate331 : State := ⟨127,[13, 37, 43, 61, 127],1,124290894030773944320,62626601044372069705⟩
private def qstop331 (s : State) := decide (s ∈ [qstate312,qstate324,qstate330])
private theorem qsaved331 (s : State) (h : qstop331 s=true) : QuickCertified s := by
  simp only [qstop331, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked312
  · subst s; exact qchecked324
  · subst s; exact qchecked330
theorem qchecked331 : QuickCertified qstate331 := quickReplay qstop331 qsaved331 44 qstate331 (by decide +kernel)

def qstate332 : State := ⟨524287,[191, 8191, 13183, 131071, 194101, 524287],0,27932570430857694039087205993718473965667614720,13972700999471712552670846828436381827853964395⟩
theorem qchecked332 : QuickCertified qstate332 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate332 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked332
