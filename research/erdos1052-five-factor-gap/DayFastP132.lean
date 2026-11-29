import DayFastP131

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate396 : State := ⟨242797,[5503, 8191, 15607, 242797],1,39879979606141173088292505089143658942300160,19949255147349240058017471460969973505285445⟩
theorem qchecked396 : QuickCertified qstate396 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate396 (by decide +kernel)

def qstate397 : State := ⟨262111,[73, 1663, 5503, 15607, 262111],1,43052336570008299741013208897625279996887040,21536177201229243610287678439627757861274535⟩
theorem qchecked397 : QuickCertified qstate397 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate397 (by decide +kernel)

def qstate398 : State := ⟨15607,[73, 1663, 5503, 8191, 15607],1,164251680846387421182598312544352337920,82164339540230068979507454626580944185⟩
private def qstop398 (s : State) := decide (s ∈ [qstate394,qstate395,qstate396,qstate397])
private theorem qsaved398 (s : State) (h : qstop398 s=true) : QuickCertified s := by
  simp only [qstop398, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked394
  · subst s; exact qchecked395
  · subst s; exact qchecked396
  · subst s; exact qchecked397
theorem qchecked398 : QuickCertified qstate398 := quickReplay qstop398 qsaved398 44 qstate398 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked398
