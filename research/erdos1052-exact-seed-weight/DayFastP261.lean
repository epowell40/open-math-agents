import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate783 : State := ⟨4194271,[31, 43, 127, 13183, 28031, 262111, 1048573, 4194271],0,3700209622535179352450904833238104205409115307574390068042792960,1850951200085832356263860934436952104630262548567912383527025385⟩
theorem qchecked783 : QuickCertified qstate783 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate783 (by decide +kernel)

def qstate784 : State := ⟨1048573,[31, 43, 127, 13183, 28031, 131071, 262111, 1048573],0,882205451276211784178733480622645409122039607248740679680,441304627213127705926455618732540673845410215164426042935⟩
private def qstop784 (s : State) := decide (s ∈ [qstate783])
private theorem qsaved784 (s : State) (h : qstop784 s=true) : QuickCertified s := by
  simp only [qstop784, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked783
theorem qchecked784 : QuickCertified qstate784 := quickReplay qstop784 qsaved784 44 qstate784 (by decide +kernel)

def qstate785 : State := ⟨524221,[31, 43, 127, 13183, 28031, 131071, 524221],0,841232373522863041280980536474838002141963044782080,420809112450788843101736320011595538418784116085385⟩
theorem qchecked785 : QuickCertified qstate785 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate785 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked785
