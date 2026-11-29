import DayFastP068

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate207 : State := ⟨524287,[31, 127, 1663, 6007, 25447, 131071, 524287],0,4025535136238194190530848719770776472195820421120,2013690141449238417987282878648168522042809566215⟩
private def qstop207 (s : State) := decide (s ∈ [qstate206])
private theorem qsaved207 (s : State) (h : qstop207 s=true) : QuickCertified s := by
  simp only [qstop207, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked206
theorem qchecked207 : QuickCertified qstate207 := quickReplay qstop207 qsaved207 44 qstate207 (by decide +kernel)

def qstate208 : State := ⟨4194271,[43, 6007, 16381, 253951, 524287, 1202743, 3405823, 4194271],0,772984968485768200321636753276030524886953556766011303186417748047101122235500498780160,386669218664643620199532278595089180881098243912539363444934460978328702887378113850765⟩
theorem qchecked208 : QuickCertified qstate208 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate208 (by decide +kernel)

def qstate209 : State := ⟨9621943,[43, 6007, 16381, 131071, 524287, 3405823, 8126431, 9621943],0,14410438227643818474767047534800305688282266607158125194710664492409510151460428663576844042240,7208513982796017379250386363761349042227955521876190656072861625513025200777384112476605115595⟩
theorem qchecked209 : QuickCertified qstate209 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate209 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked209
