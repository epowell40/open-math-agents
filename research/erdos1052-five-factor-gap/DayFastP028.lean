import DayFastP027

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate84 : State := ⟨770047,[127, 607, 823, 5503, 8191, 31231, 131071, 524287, 770047],0,609574637319596754703689047075318191820300768145970298880,304927077253484842885845181590479872998213009830105757605⟩
private def qstop84 (s : State) := decide (s ∈ [qstate83])
private theorem qsaved84 (s : State) (h : qstop84 s=true) : QuickCertified s := by
  simp only [qstop84, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked83
theorem qchecked84 : QuickCertified qstate84 := quickReplay qstop84 qsaved84 44 qstate84 (by decide +kernel)

def qstate85 : State := ⟨33554167,[47, 607, 31231, 1048447, 1397761, 1685503, 16777183, 33554167],0,4616800811626327670621284403430561958763702590434224730574182362911881596550907507884687360,2309455927287446986681565712749847146968659992589376352210609956495337237007287283596129165⟩
theorem qchecked85 : QuickCertified qstate85 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate85 (by decide +kernel)

def qstate86 : State := ⟨1397761,[47, 607, 823, 31231, 131071, 524287, 1048447, 1397761],0,1160083411591897341157462898972736471843438703716500035401154560,580307465753855991093450422454945982172781420388832775830138405⟩
private def qstop86 (s : State) := decide (s ∈ [qstate85])
private theorem qsaved86 (s : State) (h : qstop86 s=true) : QuickCertified s := by
  simp only [qstop86, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked85
theorem qchecked86 : QuickCertified qstate86 := quickReplay qstop86 qsaved86 44 qstate86 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked86
