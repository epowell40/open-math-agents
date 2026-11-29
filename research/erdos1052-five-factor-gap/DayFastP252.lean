import DayFastP251

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate756 : State := ⟨33023,[31, 73, 127, 8191, 13183, 33023],0,55027463583912371499867188829880320,27526867606831231190570161452514205⟩
private def qstop756 (s : State) := decide (s ∈ [qstate753,qstate754,qstate755])
private theorem qsaved756 (s : State) (h : qstop756 s=true) : QuickCertified s := by
  simp only [qstop756, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked753
  · subst s; exact qchecked754
  · subst s; exact qchecked755
theorem qchecked756 : QuickCertified qstate756 := quickReplay qstop756 qsaved756 44 qstate756 (by decide +kernel)

def qstate757 : State := ⟨66047,[31, 73, 127, 8191, 13183, 66047],0,110054927167824742999734377659760640,55054568780195086044380808934809245⟩
theorem qchecked757 : QuickCertified qstate757 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate757 (by decide +kernel)

def qstate758 : State := ⟨31991,[73, 127, 8191, 13183, 31991],0,53307855346915109890496339178946560,26666626945163610726388578718692485⟩
theorem qchecked758 : QuickCertified qstate758 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate758 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked758
