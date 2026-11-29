import DayFastP335

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate1008 : State := ⟨3,[5, 7],2,87118848,60325895⟩
private def qstop1008 (s : State) := decide (s ∈ [qstate1006,qstate1007])
private theorem qsaved1008 (s : State) (h : qstop1008 s=true) : QuickCertified s := by
  simp only [qstop1008, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked1006
  · subst s; exact qchecked1007
theorem qchecked1008 : QuickCertified qstate1008 := quickReplay qstop1008 qsaved1008 44 qstate1008 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked1008
