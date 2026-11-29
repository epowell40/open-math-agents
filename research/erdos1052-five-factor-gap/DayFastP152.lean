import DayFastP151

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate456 : State := ⟨240607,[127, 8191, 85303, 131071, 240607],1,3625869315860802185780916817804466442070917120,1813779974854054629302358316827192014779053085⟩
private def qstop456 (s : State) := decide (s ∈ [qstate455])
private theorem qsaved456 (s : State) (h : qstop456 s=true) : QuickCertified s := by
  simp only [qstop456, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked455
theorem qchecked456 : QuickCertified qstate456 := quickReplay qstop456 qsaved456 44 qstate456 (by decide +kernel)

def qstate457 : State := ⟨524287,[73, 8191, 85303, 131071, 195071, 210943, 524287],0,325112835067625591257693635957954227541510670352394485760,162630973754421261811484641760571600562687670632238446205⟩
theorem qchecked457 : QuickCertified qstate457 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate457 (by decide +kernel)

def qstate458 : State := ⟨4194271,[73, 103, 85303, 195071, 524221, 524287, 4194271],0,888230489443536579694946612734127723553065975497220092125629456056320,444318395088554125590656180191640227102707594045822647754177912738935⟩
theorem qchecked458 : QuickCertified qstate458 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate458 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked458
