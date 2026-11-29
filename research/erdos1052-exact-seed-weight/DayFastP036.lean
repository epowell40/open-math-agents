import DayFastP033
import DayFastP035

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate108 : State := ⟨127,[19, 43, 47, 61, 103, 127],0,16327898500042724474880,8193929071778518633565⟩
private def qstop108 (s : State) := decide (s ∈ [qstate100,qstate107])
private theorem qsaved108 (s : State) (h : qstop108 s=true) : QuickCertified s := by
  simp only [qstop108, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked100
  · subst s; exact qchecked107
theorem qchecked108 : QuickCertified qstate108 := quickReplay qstop108 qsaved108 44 qstate108 (by decide +kernel)

def qstate109 : State := ⟨4831,[43, 103, 487, 751, 4831],0,34381791197162733280855263805440,17213586344875037358640758073715⟩
theorem qchecked109 : QuickCertified qstate109 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate109 (by decide +kernel)

def qstate110 : State := ⟨151,[43, 47, 61, 103, 151],0,19389379468800735313920,9742388108965010343845⟩
private def qstop110 (s : State) := decide (s ∈ [qstate109])
private theorem qsaved110 (s : State) (h : qstop110 s=true) : QuickCertified s := by
  simp only [qstop110, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked109
theorem qchecked110 : QuickCertified qstate110 := quickReplay qstop110 qsaved110 44 qstate110 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked110
