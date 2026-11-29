import DayFastP138

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate417 : State := ⟨242797,[1951, 4127, 8191, 242797],0,1916323981586742684278535290675150192640,958610563883324296120848226432350187715⟩
theorem qchecked417 : QuickCertified qstate417 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate417 (by decide +kernel)

def qstate418 : State := ⟨8191,[73, 1663, 1951, 4127, 8191],0,7892667903305392483787079344455680,3948197728486448745745821515226095⟩
private def qstop418 (s : State) := decide (s ∈ [qstate416,qstate417])
private theorem qsaved418 (s : State) (h : qstop418 s=true) : QuickCertified s := by
  simp only [qstop418, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked416
  · subst s; exact qchecked417
theorem qchecked418 : QuickCertified qstate418 := quickReplay qstop418 qsaved418 44 qstate418 (by decide +kernel)

def qstate419 : State := ⟨15607,[1663, 6277, 8191, 15607],1,187349573465410652286401200245901885440,93720799435584979644624439885707538915⟩
theorem qchecked419 : QuickCertified qstate419 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate419 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked419
