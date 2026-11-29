import DayFastP273

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate822 : State := ⟨131071,[31, 43, 73, 127, 8191, 9887, 131071],0,163802682296297291906581399307550720,81940227329776402892994840004218365⟩
private def qstop822 (s : State) := decide (s ∈ [qstate820,qstate821])
private theorem qsaved822 (s : State) (h : qstop822 s=true) : QuickCertified s := by
  simp only [qstop822, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked820
  · subst s; exact qchecked821
theorem qchecked822 : QuickCertified qstate822 := quickReplay qstop822 qsaved822 44 qstate822 (by decide +kernel)

def qstate823 : State := ⟨1048447,[43, 73, 127, 9887, 63487, 131071, 1048447],0,10903339897024178987522078931307092082195169280,5454167250912800210987245451743590754683663485⟩
theorem qchecked823 : QuickCertified qstate823 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate823 (by decide +kernel)

def qstate824 : State := ⟨63487,[43, 73, 127, 8191, 9887, 63487],0,79341924237269000767250365289594880,39689475265203702500687134509905405⟩
private def qstop824 (s : State) := decide (s ∈ [qstate823])
private theorem qsaved824 (s : State) (h : qstop824 s=true) : QuickCertified s := by
  simp only [qstop824, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked823
theorem qchecked824 : QuickCertified qstate824 := quickReplay qstop824 qsaved824 44 qstate824 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked824
