import DayFastP114
import DayFastP124

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate375 : State := ⟨257,[37, 61, 103, 257],0,26054478661200988078080,13053454773587189426465⟩
theorem qchecked375 : QuickCertified qstate375 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate375 (by decide +kernel)

def qstate376 : State := ⟨103,[37, 43, 61, 103],1,100986351400003829760,50791652815514355745⟩
private def qstop376 (s : State) := decide (s ∈ [qstate344,qstate374,qstate375])
private theorem qsaved376 (s : State) (h : qstop376 s=true) : QuickCertified s := by
  simp only [qstop376, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked344
  · subst s; exact qchecked374
  · subst s; exact qchecked375
theorem qchecked376 : QuickCertified qstate376 := quickReplay qstop376 qsaved376 44 qstate376 (by decide +kernel)

def qstate377 : State := ⟨16381,[43, 1663, 9343, 15607, 16381],1,4568053153503787617869134083614310232227840,2285128437553606640785715139346873290835285⟩
theorem qchecked377 : QuickCertified qstate377 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate377 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked377
