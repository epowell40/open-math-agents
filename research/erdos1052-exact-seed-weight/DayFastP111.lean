import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate333 : State := ⟨4534951,[37, 191, 262111, 499711, 1048573, 4194271, 4534951],0,375937756933918771085831612600934270939904952913532414701824365339607040,188054836375528849152919223521984735466911084989819161167507731331408235⟩
theorem qchecked333 : QuickCertified qstate333 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate333 (by decide +kernel)

def qstate334 : State := ⟨4194271,[37, 43, 191, 13183, 262111, 499711, 1048573, 4194271],0,82897846974768149935397687252463591883641756938889852572160491520,41467887166923931295601479160851955283951488117472308117002307485⟩
private def qstop334 (s : State) := decide (s ∈ [qstate333])
private theorem qsaved334 (s : State) (h : qstop334 s=true) : QuickCertified s := by
  simp only [qstop334, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked333
theorem qchecked334 : QuickCertified qstate334 := quickReplay qstop334 qsaved334 44 qstate334 (by decide +kernel)

def qstate335 : State := ⟨499711,[37, 43, 191, 13183, 131071, 262111, 499711],0,35951553173971617202099827827553114433184071680,17984056590992841107489801565862904800653174785⟩
private def qstop335 (s : State) := decide (s ∈ [qstate334])
private theorem qsaved335 (s : State) (h : qstop335 s=true) : QuickCertified s := by
  simp only [qstop335, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked334
theorem qchecked335 : QuickCertified qstate335 := quickReplay qstop335 qsaved335 44 qstate335 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked335
