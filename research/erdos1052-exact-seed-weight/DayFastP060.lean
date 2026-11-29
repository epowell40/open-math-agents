import DayFastP052
import DayFastP059

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate180 : State := ⟨63463,[37, 43, 127, 751, 1663, 8191, 63463],0,1970794160969234193087596143677723943895040,985862232787266841411760884298189821065665⟩
private def qstop180 (s : State) := decide (s ∈ [qstate179])
private theorem qsaved180 (s : State) (h : qstop180 s=true) : QuickCertified s := by
  simp only [qstop180, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked179
theorem qchecked180 : QuickCertified qstate180 := quickReplay qstop180 qsaved180 44 qstate180 (by decide +kernel)

def qstate181 : State := ⟨8191,[37, 43, 127, 751, 1663, 7933, 8191],0,31053733785598673154664000751256207360,15534441056793199839461747542634130455⟩
private def qstop181 (s : State) := decide (s ∈ [qstate156,qstate180])
private theorem qsaved181 (s : State) (h : qstop181 s=true) : QuickCertified s := by
  simp only [qstop181, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked156
  · subst s; exact qchecked180
theorem qchecked181 : QuickCertified qstate181 := quickReplay qstop181 qsaved181 44 qstate181 (by decide +kernel)

def qstate182 : State := ⟨3967,[37, 43, 127, 751, 1663, 3967],0,477784092198114196064430981120,239067891565139693071670139485⟩
private def qstop182 (s : State) := decide (s ∈ [qstate181])
private theorem qsaved182 (s : State) (h : qstop182 s=true) : QuickCertified s := by
  simp only [qstop182, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked181
theorem qchecked182 : QuickCertified qstate182 := quickReplay qstop182 qsaved182 44 qstate182 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked182
