import DayFastP041

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate126 : State := ⟨4194271,[73, 127, 1033, 8191, 13183, 524287, 2029567, 4194271],0,1090713360880381009886579103304909220050516005327550367662080,545606116721328613599278272515960831662483346333098525883905⟩
theorem qchecked126 : QuickCertified qstate126 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate126 (by decide +kernel)

def qstate127 : State := ⟨2029567,[73, 127, 1033, 8191, 13183, 131071, 524287, 2029567],0,260048313719372756437011978075076966884960251821424640,130083658571734781467215225844005032498492192405569055⟩
private def qstop127 (s : State) := decide (s ∈ [qstate125,qstate126])
private theorem qsaved127 (s : State) (h : qstop127 s=true) : QuickCertified s := by
  simp only [qstop127, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked125
  · subst s; exact qchecked126
theorem qchecked127 : QuickCertified qstate127 := quickReplay qstop127 qsaved127 44 qstate127 (by decide +kernel)

def qstate128 : State := ⟨131071,[73, 127, 991, 1033, 8191, 13183, 131071],0,244388360300242078011278437162087832616960,122250392113461666079678299013404353611295⟩
private def qstop128 (s : State) := decide (s ∈ [qstate127])
private theorem qsaved128 (s : State) (h : qstop128 s=true) : QuickCertified s := by
  simp only [qstop128, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked127
theorem qchecked128 : QuickCertified qstate128 := quickReplay qstop128 qsaved128 44 qstate128 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked128
