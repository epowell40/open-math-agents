import DayFastP028

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate87 : State := ⟨524287,[47, 127, 607, 823, 5503, 8191, 31231, 131071, 524287],0,791606026273163172560267732758630879919564453314560,395985020724040016889677099697135204731935855642715⟩
private def qstop87 (s : State) := decide (s ∈ [qstate84,qstate86])
private theorem qsaved87 (s : State) (h : qstop87 s=true) : QuickCertified s := by
  simp only [qstop87, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked84
  · subst s; exact qchecked86
theorem qchecked87 : QuickCertified qstate87 := quickReplay qstop87 qsaved87 44 qstate87 (by decide +kernel)

def qstate88 : State := ⟨131071,[47, 127, 607, 823, 5503, 8191, 31231, 131071],0,1509868671938253731842551675336133727873925120,755282928480088228183565680051451218000705445⟩
private def qstop88 (s : State) := decide (s ∈ [qstate87])
private theorem qsaved88 (s : State) (h : qstop88 s=true) : QuickCertified s := by
  simp only [qstop88, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked87
theorem qchecked88 : QuickCertified qstate88 := quickReplay qstop88 qsaved88 44 qstate88 (by decide +kernel)

def qstate89 : State := ⟨31231,[47, 127, 607, 823, 5503, 8191, 31231],0,11519383788591413359394467737855024168960,5762395407680480260191542599441914824795⟩
private def qstop89 (s : State) := decide (s ∈ [qstate88])
private theorem qsaved89 (s : State) (h : qstop89 s=true) : QuickCertified s := by
  simp only [qstop89, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked88
theorem qchecked89 : QuickCertified qstate89 := quickReplay qstop89 qsaved89 44 qstate89 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked89
