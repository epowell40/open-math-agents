import DayFastP092
import DayFastP103
import DayFastP110
import DayFastP125
import DayFastP145
import DayFastP306
import DayFastP312
import DayFastP317
import DayFastP318
import DayFastP319
import DayFastP321
import DayFastP322
import DayFastP324

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate975 : State := ⟨127,[31, 43, 73, 103, 127],1,15428108394529617346560,7719498577912026100195⟩
private def qstop975 (s : State) := decide (s ∈ [qstate919,qstate938,qstate953,qstate954,qstate955,qstate957,qstate964,qstate966,qstate974])
private theorem qsaved975 (s : State) (h : qstop975 s=true) : QuickCertified s := by
  simp only [qstop975, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h
  · subst s; exact qchecked919
  · subst s; exact qchecked938
  · subst s; exact qchecked953
  · subst s; exact qchecked954
  · subst s; exact qchecked955
  · subst s; exact qchecked957
  · subst s; exact qchecked964
  · subst s; exact qchecked966
  · subst s; exact qchecked974
theorem qchecked975 : QuickCertified qstate975 := quickReplay qstop975 qsaved975 44 qstate975 (by decide +kernel)

def qstate976 : State := ⟨103,[31, 43, 73, 103],1,120532096832262635520,60783453369386032285⟩
private def qstop976 (s : State) := decide (s ∈ [qstate975])
private theorem qsaved976 (s : State) (h : qstop976 s=true) : QuickCertified s := by
  simp only [qstop976, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked975
theorem qchecked976 : QuickCertified qstate976 := quickReplay qstop976 qsaved976 44 qstate976 (by decide +kernel)

def qstate977 : State := ⟨43,[13, 31, 37, 43],1,15661654993797120,8083981030640515⟩
private def qstop977 (s : State) := decide (s ∈ [qstate277,qstate311,qstate331,qstate376,qstate437,qstate976])
private theorem qsaved977 (s : State) (h : qstop977 s=true) : QuickCertified s := by
  simp only [qstop977, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst s; exact qchecked277
  · subst s; exact qchecked311
  · subst s; exact qchecked331
  · subst s; exact qchecked376
  · subst s; exact qchecked437
  · subst s; exact qchecked976
theorem qchecked977 : QuickCertified qstate977 := quickReplay qstop977 qsaved977 44 qstate977 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked977
