import DayFastP061
import DayFastP066

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate201 : State := ⟨6007,[31, 37, 127, 1663, 5503, 6007],0,3981698500478374640905463141498880,1992123210977757280553874078890555⟩
private def qstop201 (s : State) := decide (s ∈ [qstate199,qstate200])
private theorem qsaved201 (s : State) (h : qstop201 s=true) : QuickCertified s := by
  simp only [qstop201, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked199
  · subst s; exact qchecked200
theorem qchecked201 : QuickCertified qstate201 := quickReplay qstop201 qsaved201 44 qstate201 (by decide +kernel)

def qstate202 : State := ⟨5503,[31, 37, 127, 751, 1663, 5503],0,662732773048997110670017167360,331633629262153700774741814365⟩
private def qstop202 (s : State) := decide (s ∈ [qstate184,qstate201])
private theorem qsaved202 (s : State) (h : qstop202 s=true) : QuickCertified s := by
  simp only [qstop202, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked184
  · subst s; exact qchecked201
theorem qchecked202 : QuickCertified qstate202 := quickReplay qstop202 qsaved202 44 qstate202 (by decide +kernel)

def qstate203 : State := ⟨131071,[127, 751, 1663, 8191, 50893, 63487, 131071],0,33827659877149967025934420543618806024255428068638720,16921766817781409618937411555603772488965811999314435⟩
theorem qchecked203 : QuickCertified qstate203 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate203 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked203
