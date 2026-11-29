import DayFastP319
import DayFastP320

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate963 : State := ⟨12553,[31, 103, 127, 12553],1,1215951120143757995907187998720,608259287675820698641589160295⟩
private def qstop963 (s : State) := decide (s ∈ [qstate960,qstate961,qstate962])
private theorem qsaved963 (s : State) (h : qstop963 s=true) : QuickCertified s := by
  simp only [qstop963, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked960
  · subst s; exact qchecked961
  · subst s; exact qchecked962
theorem qchecked963 : QuickCertified qstate963 := quickReplay qstop963 qsaved963 44 qstate963 (by decide +kernel)

def qstate964 : State := ⟨6277,[31, 103, 127, 6277],1,96857664500856937701703680,48455292573553787830924015⟩
private def qstop964 (s : State) := decide (s ∈ [qstate959,qstate963])
private theorem qsaved964 (s : State) (h : qstop964 s=true) : QuickCertified s := by
  simp only [qstop964, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked959
  · subst s; exact qchecked963
theorem qchecked964 : QuickCertified qstate964 := quickReplay qstop964 qsaved964 44 qstate964 (by decide +kernel)

def qstate965 : State := ⟨63487,[43, 73, 127, 4943, 63487],0,4842646742997375535110495928320,2422504026125197659457084266995⟩
theorem qchecked965 : QuickCertified qstate965 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate965 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked965
