import DayFastP023
import DayFastP024
import DayFastP025

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate78 : State := ⟨131071,[43, 61, 103, 127, 6007, 19423, 131071],0,114190567560789750225485595284822997073920,57121734112271971738725545874688272397355⟩
private def qstop78 (s : State) := decide (s ∈ [qstate74,qstate77])
private theorem qsaved78 (s : State) (h : qstop78 s=true) : QuickCertified s := by
  simp only [qstop78, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked74
  · subst s; exact qchecked77
theorem qchecked78 : QuickCertified qstate78 := quickReplay qstop78 qsaved78 44 qstate78 (by decide +kernel)

def qstate79 : State := ⟨155383,[43, 61, 103, 127, 6007, 155383],0,135371300887037311928076581861396305674240,67717087773551401795045368499871732342915⟩
theorem qchecked79 : QuickCertified qstate79 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate79 (by decide +kernel)

def qstate80 : State := ⟨6007,[43, 61, 103, 127, 607, 6007],0,44851981655097970155548458352640,22437706368716557193627428511435⟩
private def qstop80 (s : State) := decide (s ∈ [qstate70,qstate73,qstate78,qstate79])
private theorem qsaved80 (s : State) (h : qstop80 s=true) : QuickCertified s := by
  simp only [qstop80, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked70
  · subst s; exact qchecked73
  · subst s; exact qchecked78
  · subst s; exact qchecked79
theorem qchecked80 : QuickCertified qstate80 := quickReplay qstop80 qsaved80 44 qstate80 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked80
