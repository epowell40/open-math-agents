import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate825 : State := ⟨16777183,[127, 100447, 131071, 2096893, 8126431, 10124287, 16777183],0,6647995163875335266012155793061618626060959748268950760478099120888732421161935175680,3325517553415152862257081405607315102276041834514068352773736570386559562649918294935⟩
theorem qchecked825 : QuickCertified qstate825 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate825 (by decide +kernel)

def qstate826 : State := ⟨8126431,[127, 9887, 100447, 131071, 524287, 2096893, 8126431],0,39138766696709247160728638194281829185832249321995355398839871775703040,19578334982857491387493749090589960530576283769377786771315833922967735⟩
private def qstop826 (s : State) := decide (s ∈ [qstate825])
private theorem qsaved826 (s : State) (h : qstop826 s=true) : QuickCertified s := by
  simp only [qstop826, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked825
theorem qchecked826 : QuickCertified qstate826 := quickReplay qstop826 qsaved826 44 qstate826 (by decide +kernel)

def qstate827 : State := ⟨2096893,[127, 9887, 100447, 131071, 253951, 524287, 2096893],0,4816230136019011438319872509150612370328361736367861737948446720,2409216909964225548398029724314395892929661713657297621959238185⟩
private def qstop827 (s : State) := decide (s ∈ [qstate826])
private theorem qsaved827 (s : State) (h : qstop827 s=true) : QuickCertified s := by
  simp only [qstop827, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked826
theorem qchecked827 : QuickCertified qstate827 := quickReplay qstop827 qsaved827 44 qstate827 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked827
