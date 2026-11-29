import DayFastP323

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate972 : State := ⟨524287,[43, 7873, 13183, 28031, 131071, 524287],0,3085241856467805011394127511053230701197393920,1543326767239773932652769611245470844560454435⟩
theorem qchecked972 : QuickCertified qstate972 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate972 (by decide +kernel)

def qstate973 : State := ⟨13183,[43, 73, 7873, 13183],1,1601604521772569512914148392960,801204897002331912140948903005⟩
private def qstop973 (s : State) := decide (s ∈ [qstate972])
private theorem qsaved973 (s : State) (h : qstop973 s=true) : QuickCertified s := by
  simp only [qstop973, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked972
theorem qchecked973 : QuickCertified qstate973 := quickReplay qstop973 qsaved973 44 qstate973 (by decide +kernel)

def qstate974 : State := ⟨7873,[43, 73, 103, 7873],1,121480925498526206986813440,60775612303901381486835235⟩
private def qstop974 (s : State) := decide (s ∈ [qstate971,qstate973])
private theorem qsaved974 (s : State) (h : qstop974 s=true) : QuickCertified s := by
  simp only [qstop974, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked971
  · subst s; exact qchecked973
theorem qchecked974 : QuickCertified qstate974 := quickReplay qstop974 qsaved974 44 qstate974 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked974
