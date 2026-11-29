import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate306 : State := ⟨524287,[31, 47, 13183, 16381, 50893, 131071, 524287],0,39175680564906992629610391740969813225671447858548572160,19596836527501035173002007987151360239890766279187469265⟩
theorem qchecked306 : QuickCertified qstate306 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate306 (by decide +kernel)

def qstate307 : State := ⟨13183,[31, 47, 3181, 8191, 13183],0,26868878703082212646419525795840,13442350511591631980945405505695⟩
private def qstop307 (s : State) := decide (s ∈ [qstate306])
private theorem qsaved307 (s : State) (h : qstop307 s=true) : QuickCertified s := by
  simp only [qstop307, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked306
theorem qchecked307 : QuickCertified qstate307 := quickReplay qstop307 qsaved307 44 qstate307 (by decide +kernel)

def qstate308 : State := ⟨50893,[47, 103, 3967, 50893],0,1278510531567676177445432007831060480,639559390347161373129241852893196955⟩
theorem qchecked308 : QuickCertified qstate308 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate308 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked308
