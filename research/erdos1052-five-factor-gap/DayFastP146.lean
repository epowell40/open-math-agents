import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate438 : State := ⟨26161,[43, 73, 8191, 11903, 26161],0,39361032727082668349378110905384960,19689595396783356289989218214574835⟩
theorem qchecked438 : QuickCertified qstate438 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate438 (by decide +kernel)

def qstate439 : State := ⟨11903,[43, 73, 103, 127, 8191, 11903],0,1504511609474912787607144366080,752631604173516161079057307235⟩
private def qstop439 (s : State) := decide (s ∈ [qstate438])
private theorem qsaved439 (s : State) (h : qstop439 s=true) : QuickCertified s := by
  simp only [qstop439, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked438
theorem qchecked439 : QuickCertified qstate439 := quickReplay qstop439 qsaved439 44 qstate439 (by decide +kernel)

def qstate440 : State := ⟨149503,[103, 127, 8191, 10663, 131071, 149503],1,26411039832763887725587103706251935088640,13211798671642987451454307562172698354155⟩
theorem qchecked440 : QuickCertified qstate440 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate440 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked440
