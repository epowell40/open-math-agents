import DayFastP086

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate261 : State := ⟨524287,[751, 3967, 16381, 25447, 26407, 524287],0,142649928523869859552808439784495997382957929764497653760,71357606823182660847846366414808083532878992832026472935⟩
theorem qchecked261 : QuickCertified qstate261 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate261 (by decide +kernel)

def qstate262 : State := ⟨8191,[751, 3181, 3301, 3967, 8191],0,24714142801222236189232827072553943040,12364459076764059236899102919772273245⟩
private def qstop262 (s : State) := decide (s ∈ [qstate260,qstate261])
private theorem qsaved262 (s : State) (h : qstop262 s=true) : QuickCertified s := by
  simp only [qstop262, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked260
  · subst s; exact qchecked261
theorem qchecked262 : QuickCertified qstate262 := quickReplay qstop262 qsaved262 44 qstate262 (by decide +kernel)

def qstate263 : State := ⟨524287,[751, 3181, 3301, 7933, 131071, 262111, 524287],0,3531868261496012363985504231648651776844314943380017643520,1766743593890224440952428215678155109780851724298684149495⟩
theorem qchecked263 : QuickCertified qstate263 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate263 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked263
