import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate699 : State := ⟨253951,[43, 103, 8191, 9343, 195071, 253951],0,58503524280715355950283061116755739934720,29265436356037696658008875199908386203235⟩
theorem qchecked699 : QuickCertified qstate699 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate699 (by decide +kernel)

def qstate700 : State := ⟨253951,[43, 8191, 9343, 195071, 210943, 253951],0,12340967425871220045576510044212922804789575680,6173338941251659846130366161294274710869000605⟩
theorem qchecked700 : QuickCertified qstate700 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate700 (by decide +kernel)

def qstate701 : State := ⟨195071,[31, 43, 103, 8191, 9343, 195071],0,230372370687040684658057668838031360,115240484802334689203857733184387485⟩
private def qstop701 (s : State) := decide (s ∈ [qstate699,qstate700])
private theorem qsaved701 (s : State) (h : qstop701 s=true) : QuickCertified s := by
  simp only [qstop701, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked699
  · subst s; exact qchecked700
theorem qchecked701 : QuickCertified qstate701 := quickReplay qstop701 qsaved701 44 qstate701 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked701
