import DayFastP263

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate792 : State := ⟨16777183,[31, 127, 13183, 25111, 131071, 1048447, 16777183],1,50579779206502808959580719555698336789663604148927798968320,25301455355418646307461526258299160324838614961363845738245⟩
theorem qchecked792 : QuickCertified qstate792 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate792 (by decide +kernel)

def qstate793 : State := ⟨1048447,[31, 127, 13183, 25111, 131071, 524287, 1048447],1,3014795522687407431400926374515433387966872399380480,1508087225097243459015826808248986753308860907183515⟩
private def qstop793 (s : State) := decide (s ∈ [qstate791,qstate792])
private theorem qsaved793 (s : State) (h : qstop793 s=true) : QuickCertified s := by
  simp only [qstop793, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked791
  · subst s; exact qchecked792
theorem qchecked793 : QuickCertified qstate793 := quickReplay qstop793 qsaved793 44 qstate793 (by decide +kernel)

def qstate794 : State := ⟨13393927,[31, 8191, 25111, 131071, 1048573, 13393927],1,40384806932949688194024588482047721529853260378151814430720,20201637698190953161274328168835691182010674406124219363895⟩
theorem qchecked794 : QuickCertified qstate794 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate794 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked794
