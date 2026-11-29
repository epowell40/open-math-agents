import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate480 : State := ⟨507901,[103, 8191, 9343, 131071, 262127, 507901],0,5233477429398025424355363611504092669730565201592320,2617940257347699325609997791982209802789339494076345⟩
theorem qchecked480 : QuickCertified qstate480 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate480 (by decide +kernel)

def qstate481 : State := ⟨8126431,[43, 103, 127, 9343, 262111, 524287, 786431, 4194271, 8126431],0,144800984284073871096540556527663251132771655652728579793552833207336960,72433622836749585302775232247110140020151584934558694664615812043973245⟩
theorem qchecked481 : QuickCertified qstate481 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate481 (by decide +kernel)

def qstate482 : State := ⟨4194271,[43, 103, 127, 9343, 253951, 262111, 524287, 786431, 4194271],0,17818519158724747970147360677805862540014074522832231881538273280,8913337581620958241419293690810903337535454978275050223722543395⟩
private def qstop482 (s : State) := decide (s ∈ [qstate481])
private theorem qsaved482 (s : State) (h : qstop482 s=true) : QuickCertified s := by
  simp only [qstop482, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked481
theorem qchecked482 : QuickCertified qstate482 := quickReplay qstop482 qsaved482 44 qstate482 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked482
