import DayFastP048

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate147 : State := ⟨3967,[11, 73, 103, 127, 751, 3967],0,50221623327642685381772574720,25137415943144014770251126135⟩
private def qstop147 (s : State) := decide (s ∈ [qstate146])
private theorem qsaved147 (s : State) (h : qstop147 s=true) : QuickCertified s := by
  simp only [qstop147, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked146
theorem qchecked147 : QuickCertified qstate147 := quickReplay qstop147 qsaved147 44 qstate147 (by decide +kernel)

def qstate148 : State := ⟨751,[11, 31, 73, 103, 127, 751],0,12656659104748660630487040,6336631193129320587408905⟩
private def qstop148 (s : State) := decide (s ∈ [qstate147])
private theorem qsaved148 (s : State) (h : qstop148 s=true) : QuickCertified s := by
  simp only [qstop148, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked147
theorem qchecked148 : QuickCertified qstate148 := quickReplay qstop148 qsaved148 44 qstate148 (by decide +kernel)

def qstate149 : State := ⟨1033,[31, 73, 103, 127, 1033],0,17402906269029408366919680,8716031987353646027687615⟩
theorem qchecked149 : QuickCertified qstate149 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate149 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked149
