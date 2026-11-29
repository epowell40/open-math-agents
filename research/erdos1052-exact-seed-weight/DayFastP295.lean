import DayFastP288
import DayFastP290
import DayFastP294

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate885 : State := ⟨524287,[31, 43, 103, 16381, 18541, 131071, 524287],1,2638189377422256065176876338139368689164615680,1319700204004384452695672249805983867071570165⟩
private def qstop885 (s : State) := decide (s ∈ [qstate865,qstate866,qstate870,qstate871,qstate884])
private theorem qsaved885 (s : State) (h : qstop885 s=true) : QuickCertified s := by
  simp only [qstop885, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst s; exact qchecked865
  · subst s; exact qchecked866
  · subst s; exact qchecked870
  · subst s; exact qchecked871
  · subst s; exact qchecked884
theorem qchecked885 : QuickCertified qstate885 := quickReplay qstop885 qsaved885 44 qstate885 (by decide +kernel)

def qstate886 : State := ⟨566911,[31, 16381, 18541, 131071, 566911],1,2852671082178508816569430005278140606521016320,1426990488706242181214022569336565888655280245⟩
theorem qchecked886 : QuickCertified qstate886 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate886 (by decide +kernel)

def qstate887 : State := ⟨131071,[31, 43, 103, 16381, 18541, 131071],1,5031946902126800661424400974539506319360,2517133180880671183332167781779795926795⟩
private def qstop887 (s : State) := decide (s ∈ [qstate885,qstate886])
private theorem qsaved887 (s : State) (h : qstop887 s=true) : QuickCertified s := by
  simp only [qstop887, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked885
  · subst s; exact qchecked886
theorem qchecked887 : QuickCertified qstate887 := quickReplay qstop887 qsaved887 44 qstate887 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked887
