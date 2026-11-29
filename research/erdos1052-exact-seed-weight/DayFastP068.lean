import DayFastP067

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate204 : State := ⟨50893,[31, 127, 751, 1663, 8191, 50893],0,4065092037419874704885677529873723707883520,2033547343592373546999109146489275594865155⟩
private def qstop204 (s : State) := decide (s ∈ [qstate203])
private theorem qsaved204 (s : State) (h : qstop204 s=true) : QuickCertified s := by
  simp only [qstop204, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked203
theorem qchecked204 : QuickCertified qstate204 := quickReplay qstop204 qsaved204 44 qstate204 (by decide +kernel)

def qstate205 : State := ⟨8191,[31, 127, 751, 1663, 3181, 8191],0,3138702413160050316133201304616960,1570216895007763649545527957633305⟩
private def qstop205 (s : State) := decide (s ∈ [qstate204])
private theorem qsaved205 (s : State) (h : qstop205 s=true) : QuickCertified s := by
  simp only [qstop205, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked204
theorem qchecked205 : QuickCertified qstate205 := quickReplay qstop205 qsaved205 44 qstate205 (by decide +kernel)

def qstate206 : State := ⟨1048573,[31, 127, 1663, 6007, 25447, 131071, 1048573],0,4221071479945828235141694165484922168556260202255482880,2111501112689852275664179169912746011663994955274761195⟩
theorem qchecked206 : QuickCertified qstate206 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate206 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked206
