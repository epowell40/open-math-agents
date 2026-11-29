import DayFastP113

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate342 : State := ⟨16381,[37, 43, 61, 103, 191, 16381],0,2602080784039064747316325908480,1301676453990906016979795284445⟩
theorem qchecked342 : QuickCertified qstate342 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate342 (by decide +kernel)

def qstate343 : State := ⟨8191,[37, 43, 61, 103, 191, 8191],0,158837796608415623691632640,79462575788468714790293345⟩
private def qstop343 (s : State) := decide (s ∈ [qstate341,qstate342])
private theorem qsaved343 (s : State) (h : qstop343 s=true) : QuickCertified s := by
  simp only [qstop343, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked341
  · subst s; exact qchecked342
theorem qchecked343 : QuickCertified qstate343 := quickReplay qstop343 qsaved343 44 qstate343 (by decide +kernel)

def qstate344 : State := ⟨191,[37, 43, 61, 103, 191],0,19389379468800735313920,9701205687763241947295⟩
private def qstop344 (s : State) := decide (s ∈ [qstate343])
private theorem qsaved344 (s : State) (h : qstop344 s=true) : QuickCertified s := by
  simp only [qstop344, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked343
theorem qchecked344 : QuickCertified qstate344 := quickReplay qstop344 qsaved344 44 qstate344 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked344
