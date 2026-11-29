import DayFastP302
import DayFastP303

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate912 : State := ⟨524287,[43, 73, 16381, 52321, 253951, 524287],1,377351759696336379214122589365463064241803058216960,188762543715582862635365787562210872159988388833465⟩
private def qstop912 (s : State) := decide (s ∈ [qstate907,qstate909,qstate910,qstate911])
private theorem qsaved912 (s : State) (h : qstop912 s=true) : QuickCertified s := by
  simp only [qstop912, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked907
  · subst s; exact qchecked909
  · subst s; exact qchecked910
  · subst s; exact qchecked911
theorem qchecked912 : QuickCertified qstate912 := quickReplay qstop912 qsaved912 44 qstate912 (by decide +kernel)

def qstate913 : State := ⟨26788351,[43, 73, 16381, 507901, 16777183, 26788351],1,86137322320275865714853137731394414602173518389376127620190789236162560,43088354732838768806378167216362812770490350377246867388902402149897845⟩
theorem qchecked913 : QuickCertified qstate913 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate913 (by decide +kernel)

def qstate914 : State := ⟨524287,[43, 73, 16381, 52321, 507901, 524287],1,191657713453288639675611291383897421254540256874510417920,95872684715688251515364918868634464180930262676905706965⟩
private def qstop914 (s : State) := decide (s ∈ [qstate913])
private theorem qsaved914 (s : State) (h : qstop914 s=true) : QuickCertified s := by
  simp only [qstop914, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked913
theorem qchecked914 : QuickCertified qstate914 := quickReplay qstop914 qsaved914 44 qstate914 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked914
