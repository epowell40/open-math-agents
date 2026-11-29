import DayFastP036

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate111 : State := ⟨61,[13, 19, 43, 47, 61],0,1226554875303690240,626399286887739365⟩
private def qstop111 (s : State) := decide (s ∈ [qstate108,qstate110])
private theorem qsaved111 (s : State) (h : qstop111 s=true) : QuickCertified s := by
  simp only [qstop111, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked108
  · subst s; exact qchecked110
theorem qchecked111 : QuickCertified qstate111 := quickReplay qstop111 qsaved111 44 qstate111 (by decide +kernel)

def qstate112 : State := ⟨61,[13, 19, 43, 61],1,25553226568826880,13327644401866795⟩
theorem qchecked112 : QuickCertified qstate112 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate112 (by decide +kernel)

def qstate113 : State := ⟨131071,[61, 73, 751, 9133, 131071],0,184399832015905096874786066620817080320,92243231860453516988164570753367720555⟩
theorem qchecked113 : QuickCertified qstate113 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate113 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked113
