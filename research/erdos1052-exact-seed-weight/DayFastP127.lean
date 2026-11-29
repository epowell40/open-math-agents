import DayFastP126

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate381 : State := ⟨131071,[1663, 1951, 8191, 24571, 25111, 131071],0,950095111608267100818736921163313011733162885120,475267802527095915866696610966296031552581892605⟩
private def qstop381 (s : State) := decide (s ∈ [qstate380])
private theorem qsaved381 (s : State) (h : qstop381 s=true) : QuickCertified s := by
  simp only [qstop381, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked380
theorem qchecked381 : QuickCertified qstate381 := quickReplay qstop381 qsaved381 44 qstate381 (by decide +kernel)

def qstate382 : State := ⟨24571,[43, 73, 1663, 1951, 8191, 24571],0,288652853164681085189382122644785070080,144400192661287324663232257259064937205⟩
private def qstop382 (s : State) := decide (s ∈ [qstate381])
private theorem qsaved382 (s : State) (h : qstop382 s=true) : QuickCertified s := by
  simp only [qstop382, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked381
theorem qchecked382 : QuickCertified qstate382 := quickReplay qstop382 qsaved382 44 qstate382 (by decide +kernel)

def qstate383 : State := ⟨8191,[43, 73, 1663, 1951, 6143, 8191],0,11747226646780119045636583210352640,5876854530189545588833676173499855⟩
private def qstop383 (s : State) := decide (s ∈ [qstate378,qstate379,qstate382])
private theorem qsaved383 (s : State) (h : qstop383 s=true) : QuickCertified s := by
  simp only [qstop383, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked378
  · subst s; exact qchecked379
  · subst s; exact qchecked382
theorem qchecked383 : QuickCertified qstate383 := quickReplay qstop383 qsaved383 44 qstate383 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked383
