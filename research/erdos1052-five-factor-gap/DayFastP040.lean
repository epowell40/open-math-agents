import DayFastP039

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate120 : State := ⟨60727,[487, 8191, 8263, 60727],0,1234569130769319619545992119732215396433920,617578492396417354812558785148293194618805⟩
theorem qchecked120 : QuickCertified qstate120 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate120 (by decide +kernel)

def qstate121 : State := ⟨66103,[487, 7591, 8191, 66103],0,1343860456797113425939735592853022766530560,672251075845676163900317377355338235774645⟩
theorem qchecked121 : QuickCertified qstate121 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate121 (by decide +kernel)

def qstate122 : State := ⟨1033,[13, 73, 487, 1033],0,39553961243671407718563840,19794141292585793329601405⟩
private def qstop122 (s : State) := decide (s ∈ [qstate119,qstate120,qstate121])
private theorem qsaved122 (s : State) (h : qstop122 s=true) : QuickCertified s := by
  simp only [qstop122, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked119
  · subst s; exact qchecked120
  · subst s; exact qchecked121
theorem qchecked122 : QuickCertified qstate122 := quickReplay qstop122 qsaved122 44 qstate122 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked122
