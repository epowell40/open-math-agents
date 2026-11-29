import DayFastP265

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate798 : State := ⟨131071,[31, 127, 8191, 13183, 25111, 131071],1,5484550610432823459144096132548284907520,2743537435226628409113515864539431620635⟩
private def qstop798 (s : State) := decide (s ∈ [qstate796,qstate797])
private theorem qsaved798 (s : State) (h : qstop798 s=true) : QuickCertified s := by
  simp only [qstop798, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked796
  · subst s; exact qchecked797
theorem qchecked798 : QuickCertified qstate798 := quickReplay qstop798 qsaved798 44 qstate798 (by decide +kernel)

def qstate799 : State := ⟨100650623,[127, 13183, 25111, 253951, 1048573, 100650623],0,154118629400799521450754195557764893518452884509800516416354385920,77094550330626435971480219640607548489607143677663540105154360305⟩
theorem qchecked799 : QuickCertified qstate799 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate799 (by decide +kernel)

def qstate800 : State := ⟨524287,[127, 13183, 25111, 253951, 262111, 524287],1,1460291581301712974584823712655913047296453818449920,730480356162965891945135178042039555706318579708795⟩
private def qstop800 (s : State) := decide (s ∈ [qstate799])
private theorem qsaved800 (s : State) (h : qstop800 s=true) : QuickCertified s := by
  simp only [qstop800, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked799
theorem qchecked800 : QuickCertified qstate800 := quickReplay qstop800 qsaved800 44 qstate800 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked800
