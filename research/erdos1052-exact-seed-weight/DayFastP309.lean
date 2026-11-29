import DayFastP307
import DayFastP308

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate927 : State := ⟨16777183,[31, 43, 73, 127, 6143, 13183, 131071, 16777183],0,1440820882612432239338941027272753686130185994240,720739962396054498232900388877659518758033593405⟩
theorem qchecked927 : QuickCertified qstate927 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate927 (by decide +kernel)

def qstate928 : State := ⟨524287,[31, 43, 73, 127, 6143, 13183, 131071, 524287],0,85879780695761114579117748680157151887360,42959533933441299307094664752578518024035⟩
private def qstop928 (s : State) := decide (s ∈ [qstate922,qstate923,qstate924,qstate925,qstate926,qstate927])
private theorem qsaved928 (s : State) (h : qstop928 s=true) : QuickCertified s := by
  simp only [qstop928, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst s; exact qchecked922
  · subst s; exact qchecked923
  · subst s; exact qchecked924
  · subst s; exact qchecked925
  · subst s; exact qchecked926
  · subst s; exact qchecked927
theorem qchecked928 : QuickCertified qstate928 := quickReplay qstop928 qsaved928 44 qstate928 (by decide +kernel)

def qstate929 : State := ⟨699007,[31, 73, 6143, 13183, 131071, 699007],0,114499385346570177421035650767172413685760,57275909828420316171780571184686349553635⟩
theorem qchecked929 : QuickCertified qstate929 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate929 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked929
