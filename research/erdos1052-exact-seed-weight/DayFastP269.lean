import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate807 : State := ⟨149503,[31, 43, 8191, 13183, 48767, 131071, 149503],0,1592382893660802586526001296027473910295429120,796567952402254420024494704603586875432672285⟩
theorem qchecked807 : QuickCertified qstate807 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate807 (by decide +kernel)

def qstate808 : State := ⟨262111,[43, 73, 13183, 48767, 63487, 131071, 262111],0,177244693366025053621158915107328088888164671815680,88663112937100771765244373203919216796928965070915⟩
theorem qchecked808 : QuickCertified qstate808 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate808 (by decide +kernel)

def qstate809 : State := ⟨63487,[43, 73, 8191, 13183, 48767, 63487],0,5159129281604179505889687752590617477120,2580780775616840806889436440659572511715⟩
private def qstop809 (s : State) := decide (s ∈ [qstate808])
private theorem qsaved809 (s : State) (h : qstop809 s=true) : QuickCertified s := by
  simp only [qstop809, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked808
theorem qchecked809 : QuickCertified qstate809 := quickReplay qstop809 qsaved809 44 qstate809 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked809
