import DayFastP249

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate750 : State := ⟨4194271,[127, 13183, 149503, 253951, 1048447, 2113471, 4194271],0,2545035570090698049779592574000231934629102249768562369213931706122240,1273099958023407076971813634060907993380524639254130487378044484990205⟩
private def qstop750 (s : State) := decide (s ∈ [qstate749])
private theorem qsaved750 (s : State) (h : qstop750 s=true) : QuickCertified s := by
  simp only [qstop750, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked749
theorem qchecked750 : QuickCertified qstate750 := quickReplay qstop750 qsaved750 44 qstate750 (by decide +kernel)

def qstate751 : State := ⟨1048447,[127, 13183, 33023, 131071, 149503, 253951, 1048447],0,287105007216567184507173020497853752402861192337801871360,143618280632985498354201450700931355914763037912266687005⟩
private def qstop751 (s : State) := decide (s ∈ [qstate750])
private theorem qsaved751 (s : State) (h : qstop751 s=true) : QuickCertified s := by
  simp only [qstop751, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked750
theorem qchecked751 : QuickCertified qstate751 := quickReplay qstop751 qsaved751 44 qstate751 (by decide +kernel)

def qstate752 : State := ⟨149503,[31, 127, 8191, 13183, 33023, 131071, 149503],0,1078306526415976554655402452428053199097692160,539402946504391242284103771610397387319563165⟩
private def qstop752 (s : State) := decide (s ∈ [qstate751])
private theorem qsaved752 (s : State) (h : qstop752 s=true) : QuickCertified s := by
  simp only [qstop752, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked751
theorem qchecked752 : QuickCertified qstate752 := quickReplay qstop752 qsaved752 44 qstate752 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked752
