import DayFastP153

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate462 : State := ⟨85303,[73, 103, 127, 8191, 85303],1,114972018924788797888827359357829120,57513491285530018283706757967175805⟩
private def qstop462 (s : State) := decide (s ∈ [qstate460,qstate461])
private theorem qsaved462 (s : State) (h : qstop462 s=true) : QuickCertified s := by
  simp only [qstop462, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked460
  · subst s; exact qchecked461
theorem qchecked462 : QuickCertified qstate462 := quickReplay qstop462 qsaved462 44 qstate462 (by decide +kernel)

def qstate463 : State := ⟨1924861,[127, 63977, 131071, 524221, 524287, 1924861],0,1508360203984384839351138746205905597512077564236080014716653786890240,754525007890919105785008739564714555250486861575814858719571443781915⟩
theorem qchecked463 : QuickCertified qstate463 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate463 (by decide +kernel)

def qstate464 : State := ⟨131071,[73, 103, 127, 8191, 63977, 131071],0,11302209348382437987663284734312033812480,5653741019348798406598477855997021615645⟩
private def qstop464 (s : State) := decide (s ∈ [qstate463])
private theorem qsaved464 (s : State) (h : qstop464 s=true) : QuickCertified s := by
  simp only [qstop464, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked463
theorem qchecked464 : QuickCertified qstate464 := quickReplay qstop464 qsaved464 44 qstate464 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked464
