import DayFastP164

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate495 : State := ⟨7698631,[253951, 262111, 524287, 699007, 4194271, 7698631],1,121928754750018220377495408016565795741773599999500757386340914681610240,60992264750489617960858250117721105772438261801128199505682584522851765⟩
private def qstop495 (s : State) := decide (s ∈ [qstate494])
private theorem qsaved495 (s : State) (h : qstop495 s=true) : QuickCertified s := by
  simp only [qstop495, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked494
theorem qchecked495 : QuickCertified qstate495 := quickReplay qstop495 qsaved495 44 qstate495 (by decide +kernel)

def qstate496 : State := ⟨22368223,[103, 9343, 262111, 4194271, 8126431, 16777183, 22368223],1,48299546638322397905394508896617846189223113073048470314105832454602182708229402787840,24160817969372203592691584965709287241026298314889452785281115035325449716958605165885⟩
theorem qchecked496 : QuickCertified qstate496 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate496 (by decide +kernel)

def qstate497 : State := ⟨22368223,[103, 9343, 262111, 4194271, 16252861, 16777183, 22368223],1,785005866175217844665466008654502120850669143986652707326258748279770540455638747853178798080,392682416102508682255716946317362811937473923856432506485236808594154624012217552515010846985⟩
theorem qchecked497 : QuickCertified qstate497 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate497 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked497
