import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate39 : State := ⟨699007,[607, 751, 16381, 31231, 131071, 210943, 524287, 699007],0,317057141747085880628897728521714638134205308084611312601006080,158601174888145683124935101793040309725478755767277669377541785⟩
theorem qchecked39 : QuickCertified qstate39 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate39 (by decide +kernel)

def qstate40 : State := ⟨131071,[43, 103, 127, 607, 751, 16381, 31231, 131071],0,4101269415477344680822067737609214510581678080,2051590445469084967168491778834661845544590055⟩
private def qstop40 (s : State) := decide (s ∈ [qstate39])
private theorem qsaved40 (s : State) (h : qstop40 s=true) : QuickCertified s := by
  simp only [qstop40, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked39
theorem qchecked40 : QuickCertified qstate40 := quickReplay qstop40 qsaved40 44 qstate40 (by decide +kernel)

def qstate41 : State := ⟨7995391,[16381, 26161, 131071, 524287, 3340927, 6152191, 7995391],0,296003005369141920329415540389321256542094190853174597894874784994426880,148069193506103397280415218147489179344615343303606780356461534977379145⟩
theorem qchecked41 : QuickCertified qstate41 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate41 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked41
