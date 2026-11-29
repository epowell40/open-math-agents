import DayFastP331

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate996 : State := ⟨487,[11, 73, 103, 127, 383, 487],0,4073828488013568894000168960,2042575912774290005448901565⟩
private def qstop996 (s : State) := decide (s ∈ [qstate995])
private theorem qsaved996 (s : State) (h : qstop996 s=true) : QuickCertified s := by
  simp only [qstop996, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked995
theorem qchecked996 : QuickCertified qstate996 := quickReplay qstop996 qsaved996 44 qstate996 (by decide +kernel)

def qstate997 : State := ⟨1048447,[103, 487, 1051, 18541, 524287, 1048447],0,246010994557789289186739644976724996554057339371520,123061880480822576539967304252953837609928340153685⟩
theorem qchecked997 : QuickCertified qstate997 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate997 (by decide +kernel)

def qstate998 : State := ⟨18541,[103, 487, 1051, 8191, 18541],0,447546024339445331340022635219627540480,223876225678359789799338662708489534165⟩
private def qstop998 (s : State) := decide (s ∈ [qstate997])
private theorem qsaved998 (s : State) (h : qstop998 s=true) : QuickCertified s := by
  simp only [qstop998, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked997
theorem qchecked998 : QuickCertified qstate998 := quickReplay qstop998 qsaved998 44 qstate998 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked998
