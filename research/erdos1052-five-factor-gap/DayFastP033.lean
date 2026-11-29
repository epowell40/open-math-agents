import DayFastP027
import DayFastP030
import DayFastP031
import DayFastP032

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate99 : State := ⟨1951,[43, 47, 103, 127, 1213, 1951],0,23525148380079221193720327045120,11770609765098499540554330666665⟩
private def qstop99 (s : State) := decide (s ∈ [qstate93,qstate96,qstate98])
private theorem qsaved99 (s : State) (h : qstop99 s=true) : QuickCertified s := by
  simp only [qstop99, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked93
  · subst s; exact qchecked96
  · subst s; exact qchecked98
theorem qchecked99 : QuickCertified qstate99 := quickReplay qstop99 qsaved99 44 qstate99 (by decide +kernel)

def qstate100 : State := ⟨607,[43, 47, 61, 103, 127, 607],0,9927362288025976480727040,4973714946569560810573955⟩
private def qstop100 (s : State) := decide (s ∈ [qstate81,qstate90,qstate99])
private theorem qsaved100 (s : State) (h : qstop100 s=true) : QuickCertified s := by
  simp only [qstop100, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked81
  · subst s; exact qchecked90
  · subst s; exact qchecked99
theorem qchecked100 : QuickCertified qstate100 := quickReplay qstop100 qsaved100 44 qstate100 (by decide +kernel)

def qstate101 : State := ⟨249727,[19, 43, 823, 8191, 131071, 190753, 249727],0,1010173380831382894461903209015467511672809445130240,505323688565229990171186074299670054112855506729045⟩
theorem qchecked101 : QuickCertified qstate101 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate101 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked101
