import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate651 : State := ⟨524287,[103, 9343, 131071, 262111, 338581, 524287],1,7202214789332720301835829573099066291520374172549120,3602764702341440168749823967201453623070372231663745⟩
theorem qchecked651 : QuickCertified qstate651 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate651 (by decide +kernel)

def qstate652 : State := ⟨67108351,[103, 9343, 524221, 1048573, 10834591, 67108351],1,2878521863911682957118962190388536017358140827024040282451413285369756768010240,1439919036675706969676145321241973494078135519838458524950038713662667552642985⟩
theorem qchecked652 : QuickCertified qstate652 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate652 (by decide +kernel)

def qstate653 : State := ⟨524287,[103, 9343, 131071, 338581, 524221, 524287],1,3775559441293577302068982250469138729473393589482044784640,1888644915026132106702201469910313219739573601655000067645⟩
private def qstop653 (s : State) := decide (s ∈ [qstate652])
private theorem qsaved653 (s : State) (h : qstop653 s=true) : QuickCertified s := by
  simp only [qstop653, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked652
theorem qchecked653 : QuickCertified qstate653 := quickReplay qstop653 qsaved653 44 qstate653 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked653
