import DayFastP257

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate774 : State := ⟨13393927,[43, 8191, 28031, 253951, 1048573, 4194271, 13393927],0,48017442108646292522137497769037459833550898074044625890424151059988480,24019699863373094292806457328068932332253042585102503396619419114605695⟩
theorem qchecked774 : QuickCertified qstate774 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate774 (by decide +kernel)

def qstate775 : State := ⟨8126431,[43, 127, 8191, 13183, 28031, 131071, 1048573, 8126431],0,6945993552872025096299193015350525809033031466787146315029544960,3474585583285766661682581477650669313666944175825889437932413385⟩
theorem qchecked775 : QuickCertified qstate775 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate775 (by decide +kernel)

def qstate776 : State := ⟨1048573,[43, 127, 8191, 13183, 28031, 131071, 253951, 1048573],0,854740869408865427816192028106618723817910673071176417280,427565998319036568658809934847249587631636099023776789335⟩
private def qstop776 (s : State) := decide (s ∈ [qstate771,qstate772,qstate773,qstate774,qstate775])
private theorem qsaved776 (s : State) (h : qstop776 s=true) : QuickCertified s := by
  simp only [qstop776, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst s; exact qchecked771
  · subst s; exact qchecked772
  · subst s; exact qchecked773
  · subst s; exact qchecked774
  · subst s; exact qchecked775
theorem qchecked776 : QuickCertified qstate776 := quickReplay qstop776 qsaved776 44 qstate776 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked776
