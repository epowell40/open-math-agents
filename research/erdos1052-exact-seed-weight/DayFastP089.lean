import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate267 : State := ⟨131071,[31, 6007, 6361, 8191, 52813, 131071],0,43520309551862085170090278517224576891836549749350072320,21770202302618296356063653973447410090140956182923674545⟩
theorem qchecked267 : QuickCertified qstate267 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate267 (by decide +kernel)

def qstate268 : State := ⟨52813,[31, 6007, 6361, 8191, 52813],0,332033611693283730850908496988102545866672895426560,166094729594023821868023086521407558423609770146895⟩
private def qstop268 (s : State) := decide (s ∈ [qstate267])
private theorem qsaved268 (s : State) (h : qstop268 s=true) : QuickCertified s := by
  simp only [qstop268, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked267
theorem qchecked268 : QuickCertified qstate268 := quickReplay qstop268 qsaved268 44 qstate268 (by decide +kernel)

def qstate269 : State := ⟨26407,[31, 6007, 6361, 8191, 26407],0,6286848405598586186445042923999366566945751040,3144959187965535414917218990048047988631771915⟩
private def qstop269 (s : State) := decide (s ∈ [qstate268])
private theorem qsaved269 (s : State) (h : qstop269 s=true) : QuickCertified s := by
  simp only [qstop269, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked268
theorem qchecked269 : QuickCertified qstate269 := quickReplay qstop269 qsaved269 44 qstate269 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked269
