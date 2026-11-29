import DayFastP271

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate816 : State := ⟨10124287,[43, 127, 131071, 149503, 262111, 1048573, 8126431, 10124287],0,73730259466990338445562216961623245886323869231403749528877929117894353879040,36881986690801417253233273706376202671172311315987428758373273141863829665865⟩
theorem qchecked816 : QuickCertified qstate816 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate816 (by decide +kernel)

def qstate817 : State := ⟨1048573,[43, 127, 9887, 131071, 149503, 253951, 262111, 1048573],0,896151355049986140063030899484328187749440809360128772344381440,448280664148582760873473517845649954510776035221120313200373545⟩
private def qstop817 (s : State) := decide (s ∈ [qstate815,qstate816])
private theorem qsaved817 (s : State) (h : qstop817 s=true) : QuickCertified s := by
  simp only [qstop817, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked815
  · subst s; exact qchecked816
theorem qchecked817 : QuickCertified qstate817 := quickReplay qstop817 qsaved817 44 qstate817 (by decide +kernel)

def qstate818 : State := ⟨524287,[43, 127, 9887, 131071, 149503, 253951, 262111, 524287],0,854638161016758130626003409854076286222470526028805570560,427514979070205661287743931844182478960240283910724683165⟩
private def qstop818 (s : State) := decide (s ∈ [qstate817])
private theorem qsaved818 (s : State) (h : qstop818 s=true) : QuickCertified s := by
  simp only [qstop818, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked817
theorem qchecked818 : QuickCertified qstate818 := quickReplay qstop818 qsaved818 44 qstate818 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked818
