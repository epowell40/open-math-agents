import DayFastP121

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate366 : State := ⟨50893,[61, 823, 12241, 50893],0,46296822670452781666204852096341647185702097560535040,23159387181018358527744700341270422846626225498037705⟩
private def qstop366 (s : State) := decide (s ∈ [qstate365])
private theorem qsaved366 (s : State) (h : qstop366 s=true) : QuickCertified s := by
  simp only [qstop366, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked365
theorem qchecked366 : QuickCertified qstate366 := quickReplay qstop366 qsaved366 44 qstate366 (by decide +kernel)

def qstate367 : State := ⟨6121,[61, 823, 3181, 6121],0,2919971212795211702670320138050087157760,1460883296833703546323251675067089120155⟩
private def qstop367 (s : State) := decide (s ∈ [qstate366])
private theorem qsaved367 (s : State) (h : qstop367 s=true) : QuickCertified s := by
  simp only [qstop367, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked366
theorem qchecked367 : QuickCertified qstate367 := quickReplay qstop367 qsaved367 44 qstate367 (by decide +kernel)

def qstate368 : State := ⟨16777183,[823, 3061, 6361, 8191, 31231, 131071, 16777183],0,895091762797743291977552717688487755295212976537577844400466165760,447750520860971344994952451059636257321652179220274502980808036405⟩
theorem qchecked368 : QuickCertified qstate368 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate368 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked368
