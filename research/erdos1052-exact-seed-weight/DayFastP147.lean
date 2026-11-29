import DayFastP146

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate441 : State := ⟨131071,[73, 103, 127, 8191, 10663, 131071],1,176657747169064959637114081939292160,88371461921452997273996559013348885⟩
private def qstop441 (s : State) := decide (s ∈ [qstate440])
private theorem qsaved441 (s : State) (h : qstop441 s=true) : QuickCertified s := by
  simp only [qstop441, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked440
theorem qchecked441 : QuickCertified qstate441 := quickReplay qstop441 qsaved441 44 qstate441 (by decide +kernel)

def qstate442 : State := ⟨79103,[73, 127, 8191, 10663, 79103],0,106615710693830219780992678357893120,53333290753657913980704731081878805⟩
theorem qchecked442 : QuickCertified qstate442 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate442 (by decide +kernel)

def qstate443 : State := ⟨131071,[73, 103, 8191, 10663, 48767, 131071],0,8615245013940959951582779548015400058880,4309611083523498318060990193403985074795⟩
theorem qchecked443 : QuickCertified qstate443 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate443 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked443
