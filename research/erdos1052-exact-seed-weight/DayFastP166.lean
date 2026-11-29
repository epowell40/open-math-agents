import DayFastP165

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate498 : State := ⟨16252861,[103, 9343, 262111, 524287, 699007, 4194271, 16252861],1,2091810464924547884194900106314609363135642693378526861315190637732417115258880,1046383611220838724985068774687025074597144112741288954126947340290889059326665⟩
private def qstop498 (s : State) := decide (s ∈ [qstate497])
private theorem qsaved498 (s : State) (h : qstop498 s=true) : QuickCertified s := by
  simp only [qstop498, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked497
theorem qchecked498 : QuickCertified qstate498 := quickReplay qstop498 qsaved498 44 qstate498 (by decide +kernel)

def qstate499 : State := ⟨8126431,[103, 9343, 262111, 524287, 699007, 4194271, 8126431],1,128704130074109278980828121614187665110036785729093550496841149437706240,64381502507210190561838237260936709825866603593132861600609722823008765⟩
private def qstop499 (s : State) := decide (s ∈ [qstate496,qstate498])
private theorem qsaved499 (s : State) (h : qstop499 s=true) : QuickCertified s := by
  simp only [qstop499, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked496
  · subst s; exact qchecked498
theorem qchecked499 : QuickCertified qstate499 := quickReplay qstop499 qsaved499 44 qstate499 (by decide +kernel)

def qstate500 : State := ⟨4194271,[103, 9343, 253951, 262111, 524287, 699007, 4194271],1,15837716980110001410314898545165660047366025548370250375175864320,7922481899767584387517501503542786473652037849473263429002193315⟩
private def qstop500 (s : State) := decide (s ∈ [qstate495,qstate499])
private theorem qsaved500 (s : State) (h : qstop500 s=true) : QuickCertified s := by
  simp only [qstop500, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked495
  · subst s; exact qchecked499
theorem qchecked500 : QuickCertified qstate500 := quickReplay qstop500 qsaved500 44 qstate500 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked500
