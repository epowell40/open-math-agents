import DayFastP009
import DayFastP010
import DayFastP011

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate36 : State := ⟨52321,[43, 61, 751, 8191, 19423, 52321],0,1626056390975626331414099358293910375849000960,813400511654906921267660911302747466260776765⟩
theorem qchecked36 : QuickCertified qstate36 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate36 (by decide +kernel)

def qstate37 : State := ⟨26161,[43, 61, 751, 8191, 19423, 26161],0,31077871468514703784528484352545972551680,15546348725271056005574452156930247247965⟩
private def qstop37 (s : State) := decide (s ∈ [qstate35,qstate36])
private theorem qsaved37 (s : State) (h : qstop37 s=true) : QuickCertified s := by
  simp only [qstop37, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked35
  · subst s; exact qchecked36
theorem qchecked37 : QuickCertified qstate37 := quickReplay qstop37 qsaved37 44 qstate37 (by decide +kernel)

def qstate38 : State := ⟨19423,[43, 61, 103, 127, 751, 8191, 19423],0,1187901210477589778477504944291184640,594256669289058369541472120978947565⟩
private def qstop38 (s : State) := decide (s ∈ [qstate27,qstate28,qstate30,qstate37])
private theorem qsaved38 (s : State) (h : qstop38 s=true) : QuickCertified s := by
  simp only [qstop38, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked27
  · subst s; exact qchecked28
  · subst s; exact qchecked30
  · subst s; exact qchecked37
theorem qchecked38 : QuickCertified qstate38 := quickReplay qstop38 qsaved38 44 qstate38 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked38
