import DayFastP115
import DayFastP123

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate372 : State := ⟨6121,[103, 1951, 3181, 6121],0,6917213358466326751956874890138070548480,3463163198204806341283917397394764123235⟩
theorem qchecked372 : QuickCertified qstate372 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate372 (by decide +kernel)

def qstate373 : State := ⟨3061,[37, 43, 103, 1951, 3061],0,355089369621916010322934754181120,177863530722322831454174483111735⟩
private def qstop373 (s : State) := decide (s ∈ [qstate372])
private theorem qsaved373 (s : State) (h : qstop373 s=true) : QuickCertified s := by
  simp only [qstop373, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked372
theorem qchecked373 : QuickCertified qstate373 := quickReplay qstop373 qsaved373 44 qstate373 (by decide +kernel)

def qstate374 : State := ⟨383,[37, 43, 61, 103, 383],0,38778758937601470627840,19453203028341998250335⟩
private def qstop374 (s : State) := decide (s ∈ [qstate347,qstate371,qstate373])
private theorem qsaved374 (s : State) (h : qstop374 s=true) : QuickCertified s := by
  simp only [qstop374, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked347
  · subst s; exact qchecked371
  · subst s; exact qchecked373
theorem qchecked374 : QuickCertified qstate374 := quickReplay qstop374 qsaved374 44 qstate374 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked374
