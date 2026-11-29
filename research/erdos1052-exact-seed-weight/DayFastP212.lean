import DayFastP211

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate636 : State := ⟨253951,[43, 103, 8191, 9343, 131071, 195071, 253951],0,7668173934521923135115501386695408344723619840,3835850008622216938661881281327192088044214685⟩
private def qstop636 (s : State) := decide (s ∈ [qstate635])
private theorem qsaved636 (s : State) (h : qstop636 s=true) : QuickCertified s := by
  simp only [qstop636, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked635
theorem qchecked636 : QuickCertified qstate636 := quickReplay qstop636 qsaved636 44 qstate636 (by decide +kernel)

def qstate637 : State := ⟨1048447,[31, 43, 9343, 131071, 195071, 210943, 1048447],0,6678122640371524600952052027269651865205688280023040,3340590863993996410374107486593223656292397157617635⟩
theorem qchecked637 : QuickCertified qstate637 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate637 (by decide +kernel)

def qstate638 : State := ⟨408703,[43, 8191, 9343, 131071, 195071, 408703],0,12340967425871220045576510044212922804789575680,6173330312044157847308838576427213863934123805⟩
theorem qchecked638 : QuickCertified qstate638 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate638 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked638
