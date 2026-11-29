import DayFastP306

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate921 : State := ⟨25111,[31, 103, 127, 6143, 25111],0,2380373962773060100957069639680,1190785711756656015310465390235⟩
private def qstop921 (s : State) := decide (s ∈ [qstate920])
private theorem qsaved921 (s : State) (h : qstop921 s=true) : QuickCertified s := by
  simp only [qstop921, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked920
theorem qchecked921 : QuickCertified qstate921 := quickReplay qstop921 qsaved921 44 qstate921 (by decide +kernel)

def qstate922 : State := ⟨6428671,[31, 127, 6143, 13183, 131071, 524287, 6428671],0,552092941524979995983566055643163237938018385920,276172709971430011057839565549623694044091107485⟩
theorem qchecked922 : QuickCertified qstate922 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate922 (by decide +kernel)

def qstate923 : State := ⟨16777183,[31, 73, 6143, 13183, 131071, 11184127, 16777183],0,16114325176210416556093351833469968138151824823387422720,8060847273412697807158033527557131520548729978907882435⟩
theorem qchecked923 : QuickCertified qstate923 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate923 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked923
