import DayFastP280

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate843 : State := ⟨131071,[43, 8191, 28031, 52321, 63487, 131071],0,40356506103527123451540884908331784187012511170560,20187679629240520063734397052626705243423917450515⟩
theorem qchecked843 : QuickCertified qstate843 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate843 (by decide +kernel)

def qstate844 : State := ⟨26161,[31, 43, 73, 8191, 26161],1,3306538367530466091177596682240,1654170830612732612785786626445⟩
private def qstop844 (s : State) := decide (s ∈ [qstate842,qstate843])
private theorem qsaved844 (s : State) (h : qstop844 s=true) : QuickCertified s := by
  simp only [qstop844, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked842
  · subst s; exact qchecked843
theorem qchecked844 : QuickCertified qstate844 := quickReplay qstop844 qsaved844 44 qstate844 (by decide +kernel)

def qstate845 : State := ⟨63487,[43, 73, 103, 127, 16381, 63487],1,131450182327562780195094608027320320,65758399344523298337590366178493015⟩
theorem qchecked845 : QuickCertified qstate845 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate845 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked845
