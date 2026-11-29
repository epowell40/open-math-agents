import DayFastP090

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate273 : State := ⟨8191,[37, 3301, 3967, 5503, 6007, 8191],0,256834715588744985989034940630320587735040,128489783440644997236654879141343434687545⟩
private def qstop273 (s : State) := decide (s ∈ [qstate272])
private theorem qsaved273 (s : State) (h : qstop273 s=true) : QuickCertified s := by
  simp only [qstop273, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked272
theorem qchecked273 : QuickCertified qstate273 := quickReplay qstop273 qsaved273 44 qstate273 (by decide +kernel)

def qstate274 : State := ⟨7933,[37, 751, 3301, 5503, 7933],0,41402451221473230980864284204738805760,20716266704322041472072984729232439405⟩
theorem qchecked274 : QuickCertified qstate274 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate274 (by decide +kernel)

def qstate275 : State := ⟨3301,[31, 37, 43, 751, 3301],0,238937199585592958118789120,119622348908944693727700785⟩
private def qstop275 (s : State) := decide (s ∈ [qstate273,qstate274])
private theorem qsaved275 (s : State) (h : qstop275 s=true) : QuickCertified s := by
  simp only [qstop275, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked273
  · subst s; exact qchecked274
theorem qchecked275 : QuickCertified qstate275 := quickReplay qstop275 qsaved275 44 qstate275 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked275
