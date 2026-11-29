import DayFastP050
import DayFastP076
import DayFastP077
import DayFastP078
import DayFastP085
import DayFastP086
import DayFastP090
import DayFastP091

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate276 : State := ⟨751,[13, 31, 37, 43, 127, 751],0,72361356627980907970560,36238215361691818760285⟩
private def qstop276 (s : State) := decide (s ∈ [qstate228,qstate233,qstate234,qstate235,qstate257,qstate259,qstate271,qstate275])
private theorem qsaved276 (s : State) (h : qstop276 s=true) : QuickCertified s := by
  simp only [qstop276, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h
  · subst s; exact qchecked228
  · subst s; exact qchecked233
  · subst s; exact qchecked234
  · subst s; exact qchecked235
  · subst s; exact qchecked257
  · subst s; exact qchecked259
  · subst s; exact qchecked271
  · subst s; exact qchecked275
theorem qchecked276 : QuickCertified qstate276 := quickReplay qstop276 qsaved276 44 qstate276 (by decide +kernel)

def qstate277 : State := ⟨127,[13, 31, 37, 43, 47, 127],0,96225208281889505280,48253282771893234035⟩
private def qstop277 (s : State) := decide (s ∈ [qstate152,qstate276])
private theorem qsaved277 (s : State) (h : qstop277 s=true) : QuickCertified s := by
  simp only [qstop277, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked152
  · subst s; exact qchecked276
theorem qchecked277 : QuickCertified qstate277 := quickReplay qstop277 qsaved277 44 qstate277 (by decide +kernel)

def qstate278 : State := ⟨33554167,[37, 3967, 5503, 13183, 770047, 1048447, 16777183, 33554167],0,24158286438762693136614056181185159502939214807716193512717227780710173234954240,12084666437824353919330907945001566727433511039143178750626646729067614529251885⟩
theorem qchecked278 : QuickCertified qstate278 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate278 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked278
