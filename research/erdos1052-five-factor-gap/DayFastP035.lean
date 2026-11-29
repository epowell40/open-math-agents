import DayFastP033
import DayFastP034

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate105 : State := ⟨131071,[19, 43, 127, 751, 823, 1951, 8191, 131071],0,21205817892339639770537673779356127723520,10607982160640980086581337472298123765195⟩
private def qstop105 (s : State) := decide (s ∈ [qstate101,qstate102,qstate103,qstate104])
private theorem qsaved105 (s : State) (h : qstop105 s=true) : QuickCertified s := by
  simp only [qstop105, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked101
  · subst s; exact qchecked102
  · subst s; exact qchecked103
  · subst s; exact qchecked104
theorem qchecked105 : QuickCertified qstate105 := quickReplay qstop105 qsaved105 44 qstate105 (by decide +kernel)

def qstate106 : State := ⟨8191,[19, 43, 127, 751, 823, 1951, 8191],0,161787551058499448932935133204316160,80933098554531361526053341107477045⟩
private def qstop106 (s : State) := decide (s ∈ [qstate105])
private theorem qsaved106 (s : State) (h : qstop106 s=true) : QuickCertified s := by
  simp only [qstop106, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked105
theorem qchecked106 : QuickCertified qstate106 := quickReplay qstop106 qsaved106 44 qstate106 (by decide +kernel)

def qstate107 : State := ⟨823,[19, 43, 61, 127, 751, 823],0,10117549649754474135410442240,5064446323181364347403420245⟩
private def qstop107 (s : State) := decide (s ∈ [qstate106])
private theorem qsaved107 (s : State) (h : qstop107 s=true) : QuickCertified s := by
  simp only [qstop107, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked106
theorem qchecked107 : QuickCertified qstate107 := quickReplay qstop107 qsaved107 44 qstate107 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked107
