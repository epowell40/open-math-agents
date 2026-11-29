import DayFastP231

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate696 : State := ⟨210943,[31, 43, 127, 8191, 9343, 210943],1,249116579325618798107925878113566720,124617055255055268823809596562863005⟩
private def qstop696 (s : State) := decide (s ∈ [qstate694,qstate695])
private theorem qsaved696 (s : State) (h : qstop696 s=true) : QuickCertified s := by
  simp only [qstop696, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked694
  · subst s; exact qchecked695
theorem qchecked696 : QuickCertified qstate696 := quickReplay qstop696 qsaved696 44 qstate696 (by decide +kernel)

def qstate697 : State := ⟨253951,[43, 127, 8191, 9343, 79103, 253951],0,23723870082337329381413997224511185879040,11867390909318401601152790804057769088355⟩
theorem qchecked697 : QuickCertified qstate697 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate697 (by decide +kernel)

def qstate698 : State := ⟨79103,[31, 43, 127, 8191, 9343, 79103],0,93418717247107049290472204292587520,46731026494553680045177183015848605⟩
private def qstop698 (s : State) := decide (s ∈ [qstate697])
private theorem qsaved698 (s : State) (h : qstop698 s=true) : QuickCertified s := by
  simp only [qstop698, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked697
theorem qchecked698 : QuickCertified qstate698 := quickReplay qstop698 qsaved698 44 qstate698 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked698
