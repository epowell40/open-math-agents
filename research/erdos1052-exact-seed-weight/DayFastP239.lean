import DayFastP236
import DayFastP237
import DayFastP238

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate717 : State := ⟨262111,[31, 50221, 52321, 262111],1,57190002238460571818008476149929594409823806423040,28608231124305391855410501842847056919157907148145⟩
theorem qchecked717 : QuickCertified qstate717 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate717 (by decide +kernel)

def qstate718 : State := ⟨52321,[31, 8191, 50221, 52321],1,218189179581478802260134889474459751594065920,109145480824175222922389757937847159864171695⟩
private def qstop718 (s : State) := decide (s ∈ [qstate714,qstate716,qstate717])
private theorem qsaved718 (s : State) (h : qstop718 s=true) : QuickCertified s := by
  simp only [qstop718, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked714
  · subst s; exact qchecked716
  · subst s; exact qchecked717
theorem qchecked718 : QuickCertified qstate718 := quickReplay qstop718 qsaved718 44 qstate718 (by decide +kernel)

def qstate719 : State := ⟨50221,[31, 8191, 26161, 50221],1,4170123075981017588397517095570883215360,2086074058679597540612560118075861697295⟩
private def qstop719 (s : State) := decide (s ∈ [qstate710,qstate711,qstate718])
private theorem qsaved719 (s : State) (h : qstop719 s=true) : QuickCertified s := by
  simp only [qstop719, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked710
  · subst s; exact qchecked711
  · subst s; exact qchecked718
theorem qchecked719 : QuickCertified qstate719 := quickReplay qstop719 qsaved719 44 qstate719 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked719
