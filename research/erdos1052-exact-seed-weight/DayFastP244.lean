import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate732 : State := ⟨4194271,[73, 127, 13183, 262111, 507901, 524287, 2113471, 4194271],0,1133263479338262549811861591250293304163936693358423990749364902051855728640,566890944280441677378922008212022087769816027925473592866255011866518287785⟩
theorem qchecked732 : QuickCertified qstate732 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate732 (by decide +kernel)

def qstate733 : State := ⟨524287,[73, 127, 13183, 33023, 131071, 262111, 507901, 524287],0,127843250301640684839944934975913132320366470409428380113960960,63950911482529256603608894370628575032720490595845992429261385⟩
private def qstop733 (s : State) := decide (s ∈ [qstate732])
private theorem qsaved733 (s : State) (h : qstop733 s=true) : QuickCertified s := by
  simp only [qstop733, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked732
theorem qchecked733 : QuickCertified qstate733 := quickReplay qstop733 qsaved733 44 qstate733 (by decide +kernel)

def qstate734 : State := ⟨507901,[73, 127, 13183, 33023, 131071, 262111, 507901],0,243841648677140588455095167114092125550015393084389457920,121976916235819802138158860262849498524129895640834108855⟩
private def qstop734 (s : State) := decide (s ∈ [qstate733])
private theorem qsaved734 (s : State) (h : qstop734 s=true) : QuickCertified s := by
  simp only [qstop734, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked733
theorem qchecked734 : QuickCertified qstate734 := quickReplay qstop734 qsaved734 44 qstate734 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked734
