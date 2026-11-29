import DayFastP307
import DayFastP310
import DayFastP311

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate936 : State := ⟨63487,[43, 73, 103, 127, 24571, 63487],0,147875437072070228068331005453271040,73973683409759309988845734908352145⟩
theorem qchecked936 : QuickCertified qstate936 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate936 (by decide +kernel)

def qstate937 : State := ⟨24571,[31, 43, 73, 103, 127, 24571],0,2329187201866025517709346734080,1165178436684034684090376532335⟩
private def qstop937 (s : State) := decide (s ∈ [qstate936])
private theorem qsaved937 (s : State) (h : qstop937 s=true) : QuickCertified s := by
  simp only [qstop937, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked936
theorem qchecked937 : QuickCertified qstate937 := quickReplay qstop937 qsaved937 44 qstate937 (by decide +kernel)

def qstate938 : State := ⟨6143,[31, 43, 73, 103, 127, 6143],0,94790297975989968977264640,47420879764113576333497885⟩
private def qstop938 (s : State) := decide (s ∈ [qstate921,qstate930,qstate931,qstate932,qstate934,qstate935,qstate937])
private theorem qsaved938 (s : State) (h : qstop938 s=true) : QuickCertified s := by
  simp only [qstop938, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h
  · subst s; exact qchecked921
  · subst s; exact qchecked930
  · subst s; exact qchecked931
  · subst s; exact qchecked932
  · subst s; exact qchecked934
  · subst s; exact qchecked935
  · subst s; exact qchecked937
theorem qchecked938 : QuickCertified qstate938 := quickReplay qstop938 qsaved938 44 qstate938 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked938
