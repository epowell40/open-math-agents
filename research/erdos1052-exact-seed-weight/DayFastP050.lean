import DayFastP041
import DayFastP045
import DayFastP049

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate150 : State := ⟨823,[11, 31, 47, 73, 127, 823],0,13868466891373532392980480,6944137778888722827480065⟩
theorem qchecked150 : QuickCertified qstate150 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate150 (by decide +kernel)

def qstate151 : State := ⟨47,[11, 13, 31, 37, 47],0,17085441811415040,8835979266048935⟩
private def qstop151 (s : State) := decide (s ∈ [qstate124,qstate136,qstate148,qstate149,qstate150])
private theorem qsaved151 (s : State) (h : qstop151 s=true) : QuickCertified s := by
  simp only [qstop151, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst s; exact qchecked124
  · subst s; exact qchecked136
  · subst s; exact qchecked148
  · subst s; exact qchecked149
  · subst s; exact qchecked150
theorem qchecked151 : QuickCertified qstate151 := quickReplay qstop151 qsaved151 44 qstate151 (by decide +kernel)

def qstate152 : State := ⟨991,[13, 37, 43, 47, 127, 991],0,95455406615634389237760,47819003226946194928685⟩
theorem qchecked152 : QuickCertified qstate152 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate152 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked152
