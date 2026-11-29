import DayFastP147

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate444 : State := ⟨48767,[73, 103, 8191, 10663, 48767],0,65729103194739989864980923065303040,32879974086743050087822555663754645⟩
private def qstop444 (s : State) := decide (s ∈ [qstate443])
private theorem qsaved444 (s : State) (h : qstop444 s=true) : QuickCertified s := by
  simp only [qstop444, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked443
theorem qchecked444 : QuickCertified qstate444 := quickReplay qstop444 qsaved444 44 qstate444 (by decide +kernel)

def qstate445 : State := ⟨210943,[8191, 10663, 74167, 131071, 210943],1,2763862496419075322707239228651852503155998720,1382572359610962619647543320525219311385778685⟩
theorem qchecked445 : QuickCertified qstate445 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate445 (by decide +kernel)

def qstate446 : State := ⟨262111,[103, 10663, 74167, 131071, 262111],1,3434283632913932944219507967519314904937922560,1717940030008054418484790807403828327683961245⟩
theorem qchecked446 : QuickCertified qstate446 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate446 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked446
