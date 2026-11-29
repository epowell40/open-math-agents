import DayFastP030

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate93 : State := ⟨13183,[43, 47, 127, 1213, 1951, 8191, 13183],0,2540794316742364792569928022121366159360,1271013430436207217758659327994278696745⟩
private def qstop93 (s : State) := decide (s ∈ [qstate92])
private theorem qsaved93 (s : State) (h : qstop93 s=true) : QuickCertified s := by
  simp only [qstop93, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked92
theorem qchecked93 : QuickCertified qstate93 := quickReplay qstop93 qsaved93 44 qstate93 (by decide +kernel)

def qstate94 : State := ⟨262111,[43, 47, 127, 1213, 15607, 131071, 210943, 262111],0,21798849795659830002128453531430179143321225817877381120,10904664199018153354410250244683886824601045777357247215⟩
theorem qchecked94 : QuickCertified qstate94 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate94 (by decide +kernel)

def qstate95 : State := ⟨262111,[43, 47, 103, 127, 1213, 15607, 131071, 262111],0,103339510939679867652687222824210118056551624212480,51694837937348730957700659631672474671361674847505⟩
theorem qchecked95 : QuickCertified qstate95 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate95 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked95
