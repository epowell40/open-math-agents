import DayFastP274
import DayFastP276
import DayFastP277

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate834 : State := ⟨9887,[31, 43, 73, 127, 8191, 9887],0,1249715288515451750996257013760,625159091864534511013075661315⟩
private def qstop834 (s : State) := decide (s ∈ [qstate822,qstate824,qstate829,qstate833])
private theorem qsaved834 (s : State) (h : qstop834 s=true) : QuickCertified s := by
  simp only [qstop834, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked822
  · subst s; exact qchecked824
  · subst s; exact qchecked829
  · subst s; exact qchecked833
theorem qchecked834 : QuickCertified qstate834 := quickReplay qstop834 qsaved834 44 qstate834 (by decide +kernel)

def qstate835 : State := ⟨19157,[43, 73, 127, 8191, 19157],0,2421323371498687767555247964160,1211305018999584062655759122465⟩
theorem qchecked835 : QuickCertified qstate835 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate835 (by decide +kernel)

def qstate836 : State := ⟨19157,[43, 8191, 18541, 19157],0,44896177954328668586009407751454720,22458806357271288105700429889623565⟩
theorem qchecked836 : QuickCertified qstate836 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate836 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked836
