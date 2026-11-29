import DayFastP242

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate729 : State := ⟨100447,[127, 8191, 13183, 63487, 100447],1,10626316807713595452091686256812302008320,5315719371057986108016142517582219125315⟩
theorem qchecked729 : QuickCertified qstate729 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate729 (by decide +kernel)

def qstate730 : State := ⟨131071,[43, 8191, 13183, 63487, 74167, 131071],1,1028413952155935003798042503684410233732464640,514449086521019783435506827237133875180589765⟩
theorem qchecked730 : QuickCertified qstate730 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate730 (by decide +kernel)

def qstate731 : State := ⟨63487,[43, 73, 127, 8191, 13183, 63487],1,105789232316358667689667153719459840,52920638456678508148736572695871645⟩
private def qstop731 (s : State) := decide (s ∈ [qstate727,qstate728,qstate729,qstate730])
private theorem qsaved731 (s : State) (h : qstop731 s=true) : QuickCertified s := by
  simp only [qstop731, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked727
  · subst s; exact qchecked728
  · subst s; exact qchecked729
  · subst s; exact qchecked730
theorem qchecked731 : QuickCertified qstate731 := quickReplay qstop731 qsaved731 44 qstate731 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked731
