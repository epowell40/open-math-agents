import DayFastP104
import DayFastP107

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate324 : State := ⟨487,[13, 37, 43, 127, 383, 487],0,23291119214214790974013440,11681176253397322813446305⟩
private def qstop324 (s : State) := decide (s ∈ [qstate313,qstate321,qstate323])
private theorem qsaved324 (s : State) (h : qstop324 s=true) : QuickCertified s := by
  simp only [qstop324, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked313
  · subst s; exact qchecked321
  · subst s; exact qchecked323
theorem qchecked324 : QuickCertified qstate324 := quickReplay qstop324 qsaved324 44 qstate324 (by decide +kernel)

def qstate325 : State := ⟨263071,[1663, 8191, 15583, 18793, 263071],0,5222289135824631231267511723880328242959083977841794088960,2612351506908880869002833233491234858852685290865783837305⟩
theorem qchecked325 : QuickCertified qstate325 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate325 (by decide +kernel)

def qstate326 : State := ⟨18793,[1663, 8191, 8221, 15583, 18793],0,19851178140678716211788072177503984623825735835975680,9930214683142120830509000359185295448197198820340455⟩
private def qstop326 (s : State) := decide (s ∈ [qstate325])
private theorem qsaved326 (s : State) (h : qstop326 s=true) : QuickCertified s := by
  simp only [qstop326, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked325
theorem qchecked326 : QuickCertified qstate326 := quickReplay qstop326 qsaved326 44 qstate326 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked326
