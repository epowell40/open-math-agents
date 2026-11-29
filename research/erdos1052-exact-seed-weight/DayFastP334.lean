import DayFastP037
import DayFastP050
import DayFastP325
import DayFastP330
import DayFastP332
import DayFastP333

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate1002 : State := ⟨127,[11, 61, 73, 103, 127],1,21739607283200824442880,10950916587270548653765⟩
private def qstop1002 (s : State) := decide (s ∈ [qstate991,qstate996,qstate1001])
private theorem qsaved1002 (s : State) (h : qstop1002 s=true) : QuickCertified s := by
  simp only [qstop1002, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked991
  · subst s; exact qchecked996
  · subst s; exact qchecked1001
theorem qchecked1002 : QuickCertified qstate1002 := quickReplay qstop1002 qsaved1002 44 qstate1002 (by decide +kernel)

def qstate1003 : State := ⟨61,[11, 13, 37, 61],1,22068695673077760,11467973089978405⟩
private def qstop1003 (s : State) := decide (s ∈ [qstate1002])
private theorem qsaved1003 (s : State) (h : qstop1003 s=true) : QuickCertified s := by
  simp only [qstop1003, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked1002
theorem qchecked1003 : QuickCertified qstate1003 := quickReplay qstop1003 qsaved1003 44 qstate1003 (by decide +kernel)

def qstate1004 : State := ⟨31,[11, 13, 19, 31],1,9367018536960,5081069158165⟩
private def qstop1004 (s : State) := decide (s ∈ [qstate111,qstate112,qstate151,qstate977,qstate1003])
private theorem qsaved1004 (s : State) (h : qstop1004 s=true) : QuickCertified s := by
  simp only [qstop1004, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst s; exact qchecked111
  · subst s; exact qchecked112
  · subst s; exact qchecked151
  · subst s; exact qchecked977
  · subst s; exact qchecked1003
theorem qchecked1004 : QuickCertified qstate1004 := quickReplay qstop1004 qsaved1004 44 qstate1004 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked1004
