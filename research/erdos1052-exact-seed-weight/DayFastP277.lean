import DayFastP276

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate831 : State := ⟨4194271,[31, 43, 9887, 74167, 1048447, 1048573, 4194271],0,29370413878872986110079057113827452130434852753871721165089669120,14691921729339704338258741232213942152649234321261599300879073585⟩
private def qstop831 (s : State) := decide (s ∈ [qstate830])
private theorem qsaved831 (s : State) (h : qstop831 s=true) : QuickCertified s := by
  simp only [qstop831, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked830
theorem qchecked831 : QuickCertified qstate831 := quickReplay qstop831 qsaved831 44 qstate831 (by decide +kernel)

def qstate832 : State := ⟨1048447,[31, 43, 9887, 74167, 131071, 524287, 1048447],0,6678122640371524600952052027269651865205688280023040,3340592083513863835944158032957803018608279587899995⟩
private def qstop832 (s : State) := decide (s ∈ [qstate831])
private theorem qsaved832 (s : State) (h : qstop832 s=true) : QuickCertified s := by
  simp only [qstop832, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked831
theorem qchecked832 : QuickCertified qstate832 := quickReplay qstop832 qsaved832 44 qstate832 (by decide +kernel)

def qstate833 : State := ⟨131071,[31, 43, 8191, 9887, 74167, 131071],0,12148917340551777546127329223842421800960,6077260840367526473364748298592863476955⟩
private def qstop833 (s : State) := decide (s ∈ [qstate832])
private theorem qsaved833 (s : State) (h : qstop833 s=true) : QuickCertified s := by
  simp only [qstop833, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked832
theorem qchecked833 : QuickCertified qstate833 := quickReplay qstop833 qsaved833 44 qstate833 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked833
