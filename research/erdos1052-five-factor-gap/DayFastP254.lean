import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate762 : State := ⟨4194271,[43, 127, 13183, 28031, 253951, 524287, 1048447, 4194271],0,3584584908884080158056988573855476253166893898147890398043832320,1793112175151363670029400516808087201193397802418522827215826115⟩
theorem qchecked762 : QuickCertified qstate762 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate762 (by decide +kernel)

def qstate763 : State := ⟨16777183,[13183, 28031, 131071, 1048447, 8126431, 11184127, 16777183],0,1303176929541367009612510219326143973412245250928114497589812467807249330339840,651886452545598432875112838128204440832978026558055951042672106082068799950115⟩
theorem qchecked763 : QuickCertified qstate763 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate763 (by decide +kernel)

def qstate764 : State := ⟨8126431,[43, 127, 13183, 28031, 131071, 524287, 1048447, 8126431],0,6945158900107735808979334141947280862799443601777318510377041920,3474168065589341132320894684965578257218302035539849207953976515⟩
private def qstop764 (s : State) := decide (s ∈ [qstate763])
private theorem qsaved764 (s : State) (h : qstop764 s=true) : QuickCertified s := by
  simp only [qstop764, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked763
theorem qchecked764 : QuickCertified qstate764 := quickReplay qstop764 qsaved764 44 qstate764 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked764
