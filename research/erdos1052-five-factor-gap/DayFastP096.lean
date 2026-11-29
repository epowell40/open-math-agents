import DayFastP095

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate288 : State := ⟨131071,[37, 47, 103, 5503, 16381, 126943, 131071],0,3812775975331034906911128448449584825326632960,1907281465537716055152054551077012059487969745⟩
theorem qchecked288 : QuickCertified qstate288 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate288 (by decide +kernel)

def qstate289 : State := ⟨16381,[37, 47, 103, 3967, 5503, 16381],0,229149642165616197907664924804382720,114630297077962222048505860269087665⟩
private def qstop289 (s : State) := decide (s ∈ [qstate287,qstate288])
private theorem qsaved289 (s : State) (h : qstop289 s=true) : QuickCertified s := by
  simp only [qstop289, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked287
  · subst s; exact qchecked288
theorem qchecked289 : QuickCertified qstate289 := quickReplay qstop289 qsaved289 44 qstate289 (by decide +kernel)

def qstate290 : State := ⟨5503,[37, 47, 103, 3967, 5503],0,1707506313540467954685050880,854322966811909805524429115⟩
private def qstop290 (s : State) := decide (s ∈ [qstate286,qstate289])
private theorem qsaved290 (s : State) (h : qstop290 s=true) : QuickCertified s := by
  simp only [qstop290, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked286
  · subst s; exact qchecked289
theorem qchecked290 : QuickCertified qstate290 := quickReplay qstop290 qsaved290 44 qstate290 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked290
