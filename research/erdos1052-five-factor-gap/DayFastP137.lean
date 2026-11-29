import DayFastP132
import DayFastP136

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate411 : State := ⟨16381,[73, 1663, 1951, 5503, 16381],1,172396914122598586225866578427830599680,86239126418178302040963132840265422355⟩
private def qstop411 (s : State) := decide (s ∈ [qstate410])
private theorem qsaved411 (s : State) (h : qstop411 s=true) : QuickCertified s := by
  simp only [qstop411, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked410
theorem qchecked411 : QuickCertified qstate411 := quickReplay qstop411 qsaved411 44 qstate411 (by decide +kernel)

def qstate412 : State := ⟨5503,[73, 1663, 1951, 5503],1,1284613916553612057908053278720,642727692546560850245555043505⟩
private def qstop412 (s : State) := decide (s ∈ [qstate398,qstate411])
private theorem qsaved412 (s : State) (h : qstop412 s=true) : QuickCertified s := by
  simp only [qstop412, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked398
  · subst s; exact qchecked411
theorem qchecked412 : QuickCertified qstate412 := quickReplay qstop412 qsaved412 44 qstate412 (by decide +kernel)

def qstate413 : State := ⟨524287,[73, 1663, 4127, 8191, 131071, 249727, 524287],0,135447474729266606155207180163093729446567807549440,67754804486245426066445954763560114894853938191505⟩
theorem qchecked413 : QuickCertified qstate413 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate413 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked413
