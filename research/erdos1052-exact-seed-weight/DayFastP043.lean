import DayFastP042

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate129 : State := ⟨13183,[73, 127, 991, 1033, 8191, 13183],0,1864535219575821518030383584305479680,932703588997273737742737134937586145⟩
private def qstop129 (s : State) := decide (s ∈ [qstate128])
private theorem qsaved129 (s : State) (h : qstop129 s=true) : QuickCertified s := by
  simp only [qstop129, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked128
theorem qchecked129 : QuickCertified qstate129 := quickReplay qstop129 qsaved129 44 qstate129 (by decide +kernel)

def qstate130 : State := ⟨16381,[73, 103, 127, 991, 1033, 16381],0,2316809463523294000938542466481520640,1158963626743862633540451870394644515⟩
theorem qchecked130 : QuickCertified qstate130 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate130 (by decide +kernel)

def qstate131 : State := ⟨1057663,[73, 127, 991, 13183, 131071, 524287, 1057663],0,136709445704693186572925738630332593538603451406090240,68386045147871327144729589538891087805744738006549735⟩
theorem qchecked131 : QuickCertified qstate131 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate131 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked131
