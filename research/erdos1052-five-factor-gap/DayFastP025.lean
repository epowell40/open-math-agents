import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate75 : State := ⟨16777183,[127, 6007, 19423, 499711, 566911, 4194271, 16777183],0,1193469257433177817608255371635285376333070152884424286792484864414187520,597007511446715019900675180880092684763229629023520671153249222497504405⟩
theorem qchecked75 : QuickCertified qstate75 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate75 (by decide +kernel)

def qstate76 : State := ⟨4194271,[43, 127, 19423, 499711, 1048573, 1237441, 4194271],0,162817265384290950907812273287907868269275808693148998245877011730923520,81445865341574694995375099103739874847732104527754848743918692231300705⟩
theorem qchecked76 : QuickCertified qstate76 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate76 (by decide +kernel)

def qstate77 : State := ⟨524287,[43, 103, 127, 6007, 19423, 131071, 499711, 524287],0,29917129944301498618178624705511801232452595765739520,14965436281485349131004222568123314357707887136904235⟩
private def qstop77 (s : State) := decide (s ∈ [qstate75,qstate76])
private theorem qsaved77 (s : State) (h : qstop77 s=true) : QuickCertified s := by
  simp only [qstop77, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked75
  · subst s; exact qchecked76
theorem qchecked77 : QuickCertified qstate77 := quickReplay qstop77 qsaved77 44 qstate77 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked77
