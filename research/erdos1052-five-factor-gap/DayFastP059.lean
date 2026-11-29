import DayFastP053
import DayFastP054
import DayFastP058

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate177 : State := ⟨524287,[37, 43, 127, 751, 1663, 63463, 131071, 262111, 524287],0,35498337573668092258002609648936691941881366714013481697280,17757310106701682206436129157243570661987094393519246708255⟩
private def qstop177 (s : State) := decide (s ∈ [qstate161,qstate162,qstate176])
private theorem qsaved177 (s : State) (h : qstop177 s=true) : QuickCertified s := by
  simp only [qstop177, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked161
  · subst s; exact qchecked162
  · subst s; exact qchecked176
theorem qchecked177 : QuickCertified qstate177 := quickReplay qstop177 qsaved177 44 qstate177 (by decide +kernel)

def qstate178 : State := ⟨524221,[37, 43, 127, 751, 1663, 63463, 131071, 524221],0,35493868865095967597340858526963978811563365595919752888320,17755074723281833324000316740524525414510633698842529051165⟩
theorem qchecked178 : QuickCertified qstate178 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate178 (by decide +kernel)

def qstate179 : State := ⟨131071,[37, 43, 127, 751, 1663, 8191, 63463, 131071],0,258315932266559464156377401744126632774210682880,129217948713659852170680910865848038036897777215⟩
private def qstop179 (s : State) := decide (s ∈ [qstate159,qstate160,qstate177,qstate178])
private theorem qsaved179 (s : State) (h : qstop179 s=true) : QuickCertified s := by
  simp only [qstop179, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked159
  · subst s; exact qchecked160
  · subst s; exact qchecked177
  · subst s; exact qchecked178
theorem qchecked179 : QuickCertified qstate179 := quickReplay qstop179 qsaved179 44 qstate179 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked179
