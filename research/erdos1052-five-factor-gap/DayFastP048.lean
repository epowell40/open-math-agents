import DayFastP046
import DayFastP047

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate144 : State := ⟨720763,[103, 127, 6007, 9343, 63463, 524287, 720763],0,71993453540376492005137302853916486183427847921864317622309355520,36013188506745388695434223751310860490039791893563797238103419915⟩
theorem qchecked144 : QuickCertified qstate144 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate144 (by decide +kernel)

def qstate145 : State := ⟨16381,[11, 103, 127, 6007, 7933, 9343, 16381],0,3001943828265410405110852556670705710395545354240,1501686936312894963372967365045557965833455241305⟩
private def qstop145 (s : State) := decide (s ∈ [qstate143,qstate144])
private theorem qsaved145 (s : State) (h : qstop145 s=true) : QuickCertified s := by
  simp only [qstop145, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked143
  · subst s; exact qchecked144
theorem qchecked145 : QuickCertified qstate145 := quickReplay qstop145 qsaved145 44 qstate145 (by decide +kernel)

def qstate146 : State := ⟨8191,[11, 73, 103, 127, 6007, 7933, 8191],0,19611138652282507521560195201708096225280,9811889385564203303704815740631355822835⟩
private def qstop146 (s : State) := decide (s ∈ [qstate140,qstate142,qstate145])
private theorem qsaved146 (s : State) (h : qstop146 s=true) : QuickCertified s := by
  simp only [qstop146, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked140
  · subst s; exact qchecked142
  · subst s; exact qchecked145
theorem qchecked146 : QuickCertified qstate146 := quickReplay qstop146 qsaved146 44 qstate146 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked146
