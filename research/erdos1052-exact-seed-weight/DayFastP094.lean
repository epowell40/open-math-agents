import DayFastP093

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate282 : State := ⟨524287,[37, 47, 3967, 5503, 8191, 13183, 131071, 524287],0,12672996066104687060711253406100007683138519040,6339411769807014779972405551529588480485616315⟩
private def qstop282 (s : State) := decide (s ∈ [qstate279,qstate280,qstate281])
private theorem qsaved282 (s : State) (h : qstop282 s=true) : QuickCertified s := by
  simp only [qstop282, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked279
  · subst s; exact qchecked280
  · subst s; exact qchecked281
theorem qchecked282 : QuickCertified qstate282 := quickReplay qstop282 qsaved282 44 qstate282 (by decide +kernel)

def qstate283 : State := ⟨131071,[37, 47, 3967, 5503, 8191, 13183, 131071],0,24171821720322965737745768367958083502080,12091491434666537182826210742455160018245⟩
private def qstop283 (s : State) := decide (s ∈ [qstate282])
private theorem qsaved283 (s : State) (h : qstop283 s=true) : QuickCertified s := by
  simp only [qstop283, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked282
theorem qchecked283 : QuickCertified qstate283 := quickReplay qstop283 qsaved283 44 qstate283 (by decide +kernel)

def qstate284 : State := ⟨524287,[37, 47, 5503, 8191, 13183, 126943, 524287],0,12273870945858714250449595278808283808352174080,6139755920795689948303111122428459006784762395⟩
theorem qchecked284 : QuickCertified qstate284 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate284 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked284
