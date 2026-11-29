import DayFastP000
import DayFastP334

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate1005 : State := ⟨19,[11, 13, 19],1,292719329280,163905456715⟩
private def qstop1005 (s : State) := decide (s ∈ [qstate1004])
private theorem qsaved1005 (s : State) (h : qstop1005 s=true) : QuickCertified s := by
  simp only [qstop1005, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked1004
theorem qchecked1005 : QuickCertified qstate1005 := quickReplay qstop1005 qsaved1005 44 qstate1005 (by decide +kernel)

def qstate1006 : State := ⟨11,[5, 7, 11],1,1045426176,663584845⟩
private def qstop1006 (s : State) := decide (s ∈ [qstate0,qstate1,qstate1005])
private theorem qsaved1006 (s : State) (h : qstop1006 s=true) : QuickCertified s := by
  simp only [qstop1006, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked0
  · subst s; exact qchecked1
  · subst s; exact qchecked1005
theorem qchecked1006 : QuickCertified qstate1006 := quickReplay qstop1006 qsaved1006 44 qstate1006 (by decide +kernel)

def qstate1007 : State := ⟨13,[5, 13],2,1219663872,784236635⟩
theorem qchecked1007 : QuickCertified qstate1007 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate1007 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked1007
