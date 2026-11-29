import DayFastP076

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate231 : State := ⟨8191,[13, 37, 43, 127, 751, 991, 8191],0,588041959628448241310068899840,294155777029369128278304985085⟩
private def qstop231 (s : State) := decide (s ∈ [qstate229,qstate230])
private theorem qsaved231 (s : State) (h : qstop231 s=true) : QuickCertified s := by
  simp only [qstop231, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked229
  · subst s; exact qchecked230
theorem qchecked231 : QuickCertified qstate231 := quickReplay qstop231 qsaved231 44 qstate231 (by decide +kernel)

def qstate232 : State := ⟨61561,[43, 127, 751, 991, 61561],0,2093741116164981954444490984187819458560,1047359280141016526644096014072383173985⟩
theorem qchecked232 : QuickCertified qstate232 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate232 (by decide +kernel)

def qstate233 : State := ⟨991,[13, 37, 43, 127, 751, 991],0,71782465774957060706795520,35912071423436592391442435⟩
private def qstop233 (s : State) := decide (s ∈ [qstate231,qstate232])
private theorem qsaved233 (s : State) (h : qstop233 s=true) : QuickCertified s := by
  simp only [qstop233, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked231
  · subst s; exact qchecked232
theorem qchecked233 : QuickCertified qstate233 := quickReplay qstop233 qsaved233 44 qstate233 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked233
