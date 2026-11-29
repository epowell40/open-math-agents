import DayFastP027
import DayFastP029

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate90 : State := ⟨823,[43, 47, 61, 127, 607, 823],0,8180146525333404620119080960,4093367401026748547102364965⟩
private def qstop90 (s : State) := decide (s ∈ [qstate82,qstate89])
private theorem qsaved90 (s : State) (h : qstop90 s=true) : QuickCertified s := by
  simp only [qstop90, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked82
  · subst s; exact qchecked89
theorem qchecked90 : QuickCertified qstate90 := quickReplay qstop90 qsaved90 44 qstate90 (by decide +kernel)

def qstate91 : State := ⟨262111,[43, 47, 127, 1213, 13183, 131071, 249727, 262111],0,21798849795659830002128453531430179143321225817877381120,10904543764321709322895056934247274560156946930013269815⟩
theorem qchecked91 : QuickCertified qstate91 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate91 (by decide +kernel)

def qstate92 : State := ⟨131071,[43, 47, 127, 1213, 1951, 8191, 13183, 131071],0,333026992684055238091725605715491705239633920,166593001340704116238845236779538103061063895⟩
private def qstop92 (s : State) := decide (s ∈ [qstate91])
private theorem qsaved92 (s : State) (h : qstop92 s=true) : QuickCertified s := by
  simp only [qstop92, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked91
theorem qchecked92 : QuickCertified qstate92 := quickReplay qstop92 qsaved92 44 qstate92 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked92
