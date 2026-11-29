import DayFastP118
import DayFastP121
import DayFastP122

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate369 : State := ⟨3181,[61, 823, 3061, 3181],0,476963608754526576718444975179694080,238667423106306738494241410728163555⟩
private def qstop369 (s : State) := decide (s ∈ [qstate367,qstate368])
private theorem qsaved369 (s : State) (h : qstop369 s=true) : QuickCertified s := by
  simp only [qstop369, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked367
  · subst s; exact qchecked368
theorem qchecked369 : QuickCertified qstate369 := quickReplay qstop369 qsaved369 44 qstate369 (by decide +kernel)

def qstate370 : State := ⟨12241,[43, 823, 4513, 8191, 12241],0,415415089830102874542459805301747461687376609280,207812186508568588957284765884628765956593432265⟩
theorem qchecked370 : QuickCertified qstate370 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate370 (by decide +kernel)

def qstate371 : State := ⟨1531,[37, 43, 61, 823, 1531],0,48953064362542093273525125120,24511288707350286241399354355⟩
private def qstop371 (s : State) := decide (s ∈ [qstate355,qstate364,qstate369,qstate370])
private theorem qsaved371 (s : State) (h : qstop371 s=true) : QuickCertified s := by
  simp only [qstop371, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked355
  · subst s; exact qchecked364
  · subst s; exact qchecked369
  · subst s; exact qchecked370
theorem qchecked371 : QuickCertified qstate371 := quickReplay qstop371 qsaved371 44 qstate371 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked371
