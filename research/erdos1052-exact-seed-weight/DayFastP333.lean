import DayFastP332

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate999 : State := ⟨131071,[73, 487, 1051, 8191, 26161, 131071],0,82767911064775851812988260614811276185436160,41403378069036929609294650360385815142387015⟩
theorem qchecked999 : QuickCertified qstate999 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate999 (by decide +kernel)

def qstate1000 : State := ⟨8191,[73, 103, 127, 487, 1051, 8191],0,24136879750806025851581417065021440,12074657552362860136958020749069065⟩
private def qstop1000 (s : State) := decide (s ∈ [qstate998,qstate999])
private theorem qsaved1000 (s : State) (h : qstop1000 s=true) : QuickCertified s := by
  simp only [qstop1000, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked998
  · subst s; exact qchecked999
theorem qchecked1000 : QuickCertified qstate1000 := quickReplay qstop1000 qsaved1000 44 qstate1000 (by decide +kernel)

def qstate1001 : State := ⟨1051,[73, 103, 127, 487, 1051],0,2946396453955813702585622200320,1474137169132323298371141588215⟩
private def qstop1001 (s : State) := decide (s ∈ [qstate1000])
private theorem qsaved1001 (s : State) (h : qstop1001 s=true) : QuickCertified s := by
  simp only [qstop1001, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked1000
theorem qchecked1001 : QuickCertified qstate1001 := quickReplay qstop1001 qsaved1001 44 qstate1001 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked1001
