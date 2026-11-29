import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate837 : State := ⟨524287,[8191, 18541, 63487, 106291, 131071, 524287],0,28879402349629573123394555618118471476719525817179176960,14446304327549086367056674461381385183035924680240224065⟩
theorem qchecked837 : QuickCertified qstate837 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate837 (by decide +kernel)

def qstate838 : State := ⟨106291,[8191, 18541, 63487, 106291],0,420250614837708026220127876413148936651407360,210223400781204675681826842304711043196737345⟩
private def qstop838 (s : State) := decide (s ∈ [qstate837])
private theorem qsaved838 (s : State) (h : qstop838 s=true) : QuickCertified s := by
  simp only [qstop838, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked837
theorem qchecked838 : QuickCertified qstate838 := quickReplay qstop838 qsaved838 44 qstate838 (by decide +kernel)

def qstate839 : State := ⟨26573,[31, 8191, 18541, 26573],0,62275343614068798361238855913308160,31152991665280051095306025132169285⟩
private def qstop839 (s : State) := decide (s ∈ [qstate838])
private theorem qsaved839 (s : State) (h : qstop839 s=true) : QuickCertified s := by
  simp only [qstop839, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked838
theorem qchecked839 : QuickCertified qstate839 := quickReplay qstop839 qsaved839 44 qstate839 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked839
