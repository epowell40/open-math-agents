import DayFastP242
import DayFastP243
import DayFastP252
import DayFastP262
import DayFastP263
import DayFastP268
import DayFastP270

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate813 : State := ⟨131071,[31, 43, 8191, 13183, 74167, 131071],1,16198556454069036728169772298456562401280,8103219344448781379424241612253435745595⟩
theorem qchecked813 : QuickCertified qstate813 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate813 (by decide +kernel)

def qstate814 : State := ⟨13183,[31, 43, 73, 127, 8191, 13183],1,1666287051353935667995009351680,833566532623663240486029780835⟩
private def qstop814 (s : State) := decide (s ∈ [qstate726,qstate731,qstate756,qstate757,qstate758,qstate787,qstate789,qstate806,qstate812,qstate813])
private theorem qsaved814 (s : State) (h : qstop814 s=true) : QuickCertified s := by
  simp only [qstop814, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · subst s; exact qchecked726
  · subst s; exact qchecked731
  · subst s; exact qchecked756
  · subst s; exact qchecked757
  · subst s; exact qchecked758
  · subst s; exact qchecked787
  · subst s; exact qchecked789
  · subst s; exact qchecked806
  · subst s; exact qchecked812
  · subst s; exact qchecked813
theorem qchecked814 : QuickCertified qstate814 := quickReplay qstop814 qsaved814 44 qstate814 (by decide +kernel)

def qstate815 : State := ⟨11184127,[9887, 131071, 149503, 262111, 1048573, 8126431, 11184127],0,81448558096335438100781888707883998338265328183007156099363279237953083146240,40742901022287572679454078470698446266105491541433044483734904020825771502665⟩
theorem qchecked815 : QuickCertified qstate815 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate815 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked815
