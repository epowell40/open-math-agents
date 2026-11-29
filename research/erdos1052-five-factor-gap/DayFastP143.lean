import DayFastP125
import DayFastP128
import DayFastP137
import DayFastP139
import DayFastP142

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate429 : State := ⟨12553,[1663, 1951, 8191, 12553],1,150691090805020843721391636845659422720,75381379849740388894660767212487136285⟩
private def qstop429 (s : State) := decide (s ∈ [qstate428])
private theorem qsaved429 (s : State) (h : qstop429 s=true) : QuickCertified s := by
  simp only [qstop429, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked428
theorem qchecked429 : QuickCertified qstate429 := quickReplay qstop429 qsaved429 44 qstate429 (by decide +kernel)

def qstate430 : State := ⟨1951,[43, 73, 1663, 1951],1,233396423792444051218759680,116795873622853143784400335⟩
private def qstop430 (s : State) := decide (s ∈ [qstate377,qstate384,qstate412,qstate418,qstate419,qstate429])
private theorem qsaved430 (s : State) (h : qstop430 s=true) : QuickCertified s := by
  simp only [qstop430, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst s; exact qchecked377
  · subst s; exact qchecked384
  · subst s; exact qchecked412
  · subst s; exact qchecked418
  · subst s; exact qchecked419
  · subst s; exact qchecked429
theorem qchecked430 : QuickCertified qstate430 := quickReplay qstop430 qsaved430 44 qstate430 (by decide +kernel)

def qstate431 : State := ⟨1663,[43, 61, 73, 1663],1,119567840057604534435840,59864620001462400709585⟩
private def qstop431 (s : State) := decide (s ∈ [qstate430])
private theorem qsaved431 (s : State) (h : qstop431 s=true) : QuickCertified s := by
  simp only [qstop431, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked430
theorem qchecked431 : QuickCertified qstate431 := quickReplay qstop431 qsaved431 44 qstate431 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked431
