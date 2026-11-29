import DayFastP116

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate351 : State := ⟨1048447,[823, 1531, 1951, 3181, 131071, 524287, 1048447],0,179463674111747087212143709275774754317959279660425543680,89773094003752172079341414512312040211015739869865975145⟩
private def qstop351 (s : State) := decide (s ∈ [qstate350])
private theorem qsaved351 (s : State) (h : qstop351 s=true) : QuickCertified s := by
  simp only [qstop351, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked350
theorem qchecked351 : QuickCertified qstate351 := quickReplay qstop351 qsaved351 44 qstate351 (by decide +kernel)

def qstate352 : State := ⟨131071,[823, 1531, 1951, 3181, 8191, 131071],0,326482375336257837431958004626287094996664320,163316710052717120680398548306706331539843305⟩
private def qstop352 (s : State) := decide (s ∈ [qstate351])
private theorem qsaved352 (s : State) (h : qstop352 s=true) : QuickCertified s := by
  simp only [qstop352, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked351
theorem qchecked352 : QuickCertified qstate352 := quickReplay qstop352 qsaved352 44 qstate352 (by decide +kernel)

def qstate353 : State := ⟨8191,[823, 1531, 1951, 3181, 8191],0,2490862848939955424743331944475456962560,1246017120894149893419585936680931186455⟩
private def qstop353 (s : State) := decide (s ∈ [qstate352])
private theorem qsaved353 (s : State) (h : qstop353 s=true) : QuickCertified s := by
  simp only [qstop353, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked352
theorem qchecked353 : QuickCertified qstate353 := quickReplay qstop353 qsaved353 44 qstate353 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked353
