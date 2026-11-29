import DayFastP227

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate684 : State := ⟨507901,[43, 103, 127, 8191, 9343, 507901],1,152323536895217615638639411639407366635520,76197612103633559936122569335824747199785⟩
theorem qchecked684 : QuickCertified qstate684 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate684 (by decide +kernel)

def qstate685 : State := ⟨253951,[43, 103, 127, 8191, 9343, 253951],1,299907338217249815197891348408565760,150024536481782000697227548943248285⟩
private def qstop685 (s : State) := decide (s ∈ [qstate683,qstate684])
private theorem qsaved685 (s : State) (h : qstop685 s=true) : QuickCertified s := by
  simp only [qstop685, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked683
  · subst s; exact qchecked684
theorem qchecked685 : QuickCertified qstate685 := quickReplay qstop685 qsaved685 44 qstate685 (by decide +kernel)

def qstate686 : State := ⟨95231,[43, 103, 127, 8191, 9343, 95231],0,112465251831468680699209255653212160,56258831954576204497708915158493085⟩
theorem qchecked686 : QuickCertified qstate686 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate686 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked686
