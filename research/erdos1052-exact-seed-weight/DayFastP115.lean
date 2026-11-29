import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate345 : State := ⟨8191,[103, 383, 487, 6361, 8191],0,3138322075051806686365837424339189760,1570167815877665378624494235233236995⟩
theorem qchecked345 : QuickCertified qstate345 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate345 (by decide +kernel)

def qstate346 : State := ⟨8191,[37, 43, 103, 487, 1531, 8191],0,237499356298394509843687255572480,118804310261881308349706109734045⟩
theorem qchecked346 : QuickCertified qstate346 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate346 (by decide +kernel)

def qstate347 : State := ⟨487,[37, 43, 103, 383, 487],0,18924034361549517666385920,9473709874802553147913145⟩
private def qstop347 (s : State) := decide (s ∈ [qstate345,qstate346])
private theorem qsaved347 (s : State) (h : qstop347 s=true) : QuickCertified s := by
  simp only [qstop347, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked345
  · subst s; exact qchecked346
theorem qchecked347 : QuickCertified qstate347 := quickReplay qstop347 qsaved347 44 qstate347 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked347
