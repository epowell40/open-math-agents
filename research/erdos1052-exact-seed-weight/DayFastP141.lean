import DayFastP140

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate423 : State := ⟨1606783,[1663, 131071, 249727, 262111, 524287, 1606783],1,1089128348522555168130659026657928553148566551199864863246600110080,544813374639304210663038118183150244277728290740460085499973168195⟩
private def qstop423 (s : State) := decide (s ∈ [qstate422])
private theorem qsaved423 (s : State) (h : qstop423 s=true) : QuickCertified s := by
  simp only [qstop423, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked422
theorem qchecked423 : QuickCertified qstate423 := quickReplay qstop423 qsaved423 44 qstate423 (by decide +kernel)

def qstate424 : State := ⟨1048573,[1663, 12553, 131071, 249727, 262111, 1048573],1,710756186845082950083793252994061911675250078951400498831168634880,355540601740035296668917874223003604776146117432532241897607433545⟩
theorem qchecked424 : QuickCertified qstate424 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate424 (by decide +kernel)

def qstate425 : State := ⟨262111,[1663, 12553, 131071, 249727, 262111],1,1292860438311454186905718855714652384490525580056330240,646727670929759907750742365543952672339960624016185795⟩
private def qstop425 (s : State) := decide (s ∈ [qstate423,qstate424])
private theorem qsaved425 (s : State) (h : qstop425 s=true) : QuickCertified s := by
  simp only [qstop425, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked423
  · subst s; exact qchecked424
theorem qchecked425 : QuickCertified qstate425 := quickReplay qstop425 qsaved425 44 qstate425 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked425
