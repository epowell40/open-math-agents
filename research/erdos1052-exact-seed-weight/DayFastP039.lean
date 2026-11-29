import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate117 : State := ⟨131071,[8191, 9343, 66103, 101293, 131071],0,1112209892211851676095350398091528508094367112453035130880,556363506647377678359340421167750322906553828819456253985⟩
theorem qchecked117 : QuickCertified qstate117 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate117 (by decide +kernel)

def qstate118 : State := ⟨9343,[13, 487, 8191, 8263, 9343],0,25020907973396017947285593663188500480,12516926254266317032577360148022001195⟩
private def qstop118 (s : State) := decide (s ∈ [qstate117])
private theorem qsaved118 (s : State) (h : qstop118 s=true) : QuickCertified s := by
  simp only [qstop118, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked117
theorem qchecked118 : QuickCertified qstate118 := quickReplay qstop118 qsaved118 44 qstate118 (by decide +kernel)

def qstate119 : State := ⟨8263,[13, 73, 487, 8191, 8263],0,2677751281399402605659845212241920,1339711682999712836623928090337365⟩
private def qstop119 (s : State) := decide (s ∈ [qstate118])
private theorem qsaved119 (s : State) (h : qstop119 s=true) : QuickCertified s := by
  simp only [qstop119, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked118
theorem qchecked119 : QuickCertified qstate119 := quickReplay qstop119 qsaved119 44 qstate119 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked119
