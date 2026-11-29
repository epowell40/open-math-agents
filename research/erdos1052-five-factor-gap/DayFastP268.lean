import DayFastP266
import DayFastP267

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate804 : State := ⟨253951,[127, 8191, 13183, 25111, 253951],1,10626316807713595452091686256812302008320,5315623404210218210914591841945611153435⟩
private def qstop804 (s : State) := decide (s ∈ [qstate800,qstate801,qstate802,qstate803])
private theorem qsaved804 (s : State) (h : qstop804 s=true) : QuickCertified s := by
  simp only [qstop804, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked800
  · subst s; exact qchecked801
  · subst s; exact qchecked802
  · subst s; exact qchecked803
theorem qchecked804 : QuickCertified qstate804 := quickReplay qstop804 qsaved804 44 qstate804 (by decide +kernel)

def qstate805 : State := ⟨262111,[31, 127, 13183, 25111, 262111],1,10967762219251771717248362163501709393920,5486425988088034721190444543570240263035⟩
theorem qchecked805 : QuickCertified qstate805 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate805 (by decide +kernel)

def qstate806 : State := ⟨25111,[31, 127, 8191, 13183, 25111],1,41843800433600032494690674839388160,20931689200712807631844693826547685⟩
private def qstop806 (s : State) := decide (s ∈ [qstate798,qstate804,qstate805])
private theorem qsaved806 (s : State) (h : qstop806 s=true) : QuickCertified s := by
  simp only [qstop806, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked798
  · subst s; exact qchecked804
  · subst s; exact qchecked805
theorem qchecked806 : QuickCertified qstate806 := quickReplay qstop806 qsaved806 44 qstate806 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked806
