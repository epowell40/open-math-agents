import DayFastP037

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate114 : State := ⟨4567,[61, 73, 751, 4567],0,154024421934044778751422627840,77057415745614371813366005385⟩
private def qstop114 (s : State) := decide (s ∈ [qstate113])
private theorem qsaved114 (s : State) (h : qstop114 s=true) : QuickCertified s := by
  simp only [qstop114, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked113
theorem qchecked114 : QuickCertified qstate114 := quickReplay qstop114 qsaved114 44 qstate114 (by decide +kernel)

def qstate115 : State := ⟨8191,[61, 73, 571, 6007, 8191],0,1659523321238624895755292959047680,830190933934874142407783811539735⟩
theorem qchecked115 : QuickCertified qstate115 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate115 (by decide +kernel)

def qstate116 : State := ⟨131071,[11, 73, 751, 101293, 131071],0,19343864154917827252112791430887668449280,9676449932525203451705720738330623326935⟩
theorem qchecked116 : QuickCertified qstate116 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate116 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked116
