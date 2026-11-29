import DayFastP301

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate906 : State := ⟨131071,[31, 43, 73, 16381, 52321, 131071],1,371479413133521668675697168525413330316165120,185824690201636998795936778582881661343201095⟩
private def qstop906 (s : State) := decide (s ∈ [qstate903,qstate905])
private theorem qsaved906 (s : State) (h : qstop906 s=true) : QuickCertified s := by
  simp only [qstop906, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked903
  · subst s; exact qchecked905
theorem qchecked906 : QuickCertified qstate906 := quickReplay qstop906 qsaved906 44 qstate906 (by decide +kernel)

def qstate907 : State := ⟨1674271,[43, 73, 16381, 253951, 524287, 786431, 1674271],0,496859468590196590352469162151451748331095659554033673007267840,248543380214146250381486118107841065110540550753243919440045465⟩
theorem qchecked907 : QuickCertified qstate907 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate907 (by decide +kernel)

def qstate908 : State := ⟨8126431,[73, 16381, 52321, 524287, 528383, 8126431],0,1620301908244839433381731145385428080514543985414101002595860480,810521444373859127469384608762264887652008567411356345503657945⟩
theorem qchecked908 : QuickCertified qstate908 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate908 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked908
