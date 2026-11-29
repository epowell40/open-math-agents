import DayFastP060
import DayFastP067
import DayFastP068
import DayFastP069
import DayFastP075

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate228 : State := ⟨1663,[31, 37, 43, 127, 751, 1663],0,120409297428960230863011840,60264152146493494598353955⟩
private def qstop228 (s : State) := decide (s ∈ [qstate182,qstate202,qstate205,qstate207,qstate227])
private theorem qsaved228 (s : State) (h : qstop228 s=true) : QuickCertified s := by
  simp only [qstop228, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst s; exact qchecked182
  · subst s; exact qchecked202
  · subst s; exact qchecked205
  · subst s; exact qchecked207
  · subst s; exact qchecked227
theorem qchecked228 : QuickCertified qstate228 := quickReplay qstop228 qsaved228 44 qstate228 (by decide +kernel)

def qstate229 : State := ⟨6152191,[13, 43, 127, 8191, 1173343, 6152191],0,4244861782538565729583454895256474295992320,2123401788662426379245754377197320368088605⟩
theorem qchecked229 : QuickCertified qstate229 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate229 (by decide +kernel)

def qstate230 : State := ⟨6152191,[13, 37, 43, 127, 991, 1048447, 6152191],0,3793019648269385757331451064668042758717440,1897377182220164904926414049011583951122045⟩
theorem qchecked230 : QuickCertified qstate230 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate230 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked230
