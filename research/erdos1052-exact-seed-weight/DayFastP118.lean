import DayFastP116
import DayFastP117

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate354 : State := ⟨131071,[823, 1531, 15607, 50893, 131071],0,805633090027588110959609086074815164648820962398044160,403002526642522970967800606854926066734131358131991435⟩
theorem qchecked354 : QuickCertified qstate354 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate354 (by decide +kernel)

def qstate355 : State := ⟨1951,[37, 43, 823, 1531, 1951],0,95556381635682166069921044234240,47821524268040408456970140346605⟩
private def qstop355 (s : State) := decide (s ∈ [qstate349,qstate353,qstate354])
private theorem qsaved355 (s : State) (h : qstop355 s=true) : QuickCertified s := by
  simp only [qstop355, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked349
  · subst s; exact qchecked353
  · subst s; exact qchecked354
theorem qchecked355 : QuickCertified qstate355 := quickReplay qstop355 qsaved355 44 qstate355 (by decide +kernel)

def qstate356 : State := ⟨6267367,[5503, 16381, 60901, 499711, 1048573, 6267367],0,267014122265295540762064306559886624727746060411840123520681223370900102363254121678042562560,133568115258420583416855874026502684273937639449534318786540975114393915028878917342436229255⟩
theorem qchecked356 : QuickCertified qstate356 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate356 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked356
