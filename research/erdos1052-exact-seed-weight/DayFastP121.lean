import DayFastP119
import DayFastP120

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate363 : State := ⟨24481,[37, 61, 823, 5503, 8191, 24481],0,12400695177144453804677658229397250108350702089666560,6203465124961936793114752007529281475086782866271415⟩
private def qstop363 (s : State) := decide (s ∈ [qstate362])
private theorem qsaved363 (s : State) (h : qstop363 s=true) : QuickCertified s := by
  simp only [qstop363, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked362
theorem qchecked363 : QuickCertified qstate363 := quickReplay qstop363 qsaved363 44 qstate363 (by decide +kernel)

def qstate364 : State := ⟨5503,[37, 61, 823, 3061, 5503],0,825018134061883808377850767878389760,412884888196795341695633600514644465⟩
private def qstop364 (s : State) := decide (s ∈ [qstate358,qstate363])
private theorem qsaved364 (s : State) (h : qstop364 s=true) : QuickCertified s := by
  simp only [qstop364, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked358
  · subst s; exact qchecked363
theorem qchecked364 : QuickCertified qstate364 := quickReplay qstop364 qsaved364 44 qstate364 (by decide +kernel)

def qstate365 : State := ⟨783421,[823, 50893, 131071, 499711, 524287, 783421],0,487880486961410499207853040712117091542650024304855804031116254553542859077713920,244052157580335948693964556150415674151051949528791484215867176580488717730991685⟩
theorem qchecked365 : QuickCertified qstate365 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate365 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked365
