import DayFastP322

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate969 : State := ⟨210943,[43, 7873, 9343, 131071, 210943],1,31384703129758758660828933828259589652480,15699557901894421167044765779462773321565⟩
private def qstop969 (s : State) := decide (s ∈ [qstate968])
private theorem qsaved969 (s : State) (h : qstop969 s=true) : QuickCertified s := by
  simp only [qstop969, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked968
theorem qchecked969 : QuickCertified qstate969 := quickReplay qstop969 qsaved969 44 qstate969 (by decide +kernel)

def qstate970 : State := ⟨131071,[43, 103, 7873, 9343, 131071],1,148782156068713775508328911124561920,74425593178699559440440146292897955⟩
private def qstop970 (s : State) := decide (s ∈ [qstate967,qstate969])
private theorem qsaved970 (s : State) (h : qstop970 s=true) : QuickCertified s := by
  simp only [qstop970, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked967
  · subst s; exact qchecked969
theorem qchecked970 : QuickCertified qstate970 := quickReplay qstop970 qsaved970 44 qstate970 (by decide +kernel)

def qstate971 : State := ⟨9343,[43, 103, 7873, 9343],1,1135117767858228878084784783360,567826545755350607231501600605⟩
private def qstop971 (s : State) := decide (s ∈ [qstate970])
private theorem qsaved971 (s : State) (h : qstop971 s=true) : QuickCertified s := by
  simp only [qstop971, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked970
theorem qchecked971 : QuickCertified qstate971 := quickReplay qstop971 qsaved971 44 qstate971 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked971
