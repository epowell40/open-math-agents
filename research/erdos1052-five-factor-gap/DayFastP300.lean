import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate900 : State := ⟨524287,[16381, 100447, 131071, 253951, 313931, 524287],0,29809099059739437264509483763563522065925904996848525440450560,14911370868981865849659677335770068778946293038396900259552755⟩
theorem qchecked900 : QuickCertified qstate900 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate900 (by decide +kernel)

def qstate901 : State := ⟨524287,[16381, 26161, 100447, 131071, 507901, 524287],1,48227326397563101772099995612047959380782777798087992840028160,24124728605097166724241950551283414836048689618084305273219605⟩
theorem qchecked901 : QuickCertified qstate901 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate901 (by decide +kernel)

def qstate902 : State := ⟨131071,[31, 16381, 26161, 100447, 131071],1,713167770544627204142357501319535151630254080,356750304021020844747911194325695499645276665⟩
private def qstop902 (s : State) := decide (s ∈ [qstate900,qstate901])
private theorem qsaved902 (s : State) (h : qstop902 s=true) : QuickCertified s := by
  simp only [qstop902, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked900
  · subst s; exact qchecked901
theorem qchecked902 : QuickCertified qstate902 := quickReplay qstop902 qsaved902 44 qstate902 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked902
