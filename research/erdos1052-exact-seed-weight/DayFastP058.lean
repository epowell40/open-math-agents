import DayFastP054
import DayFastP055
import DayFastP057

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate174 : State := ⟨33554167,[43, 127, 751, 1663, 262111, 1048573, 4696261, 33554167],0,24601550751500518025159284360695253023856607366780691053335444445212153260038097469440,12306399928611247357979837476564250055390901852140296523229204635929328865409112038855⟩
theorem qchecked174 : QuickCertified qstate174 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate174 (by decide +kernel)

def qstate175 : State := ⟨4194271,[37, 43, 127, 751, 1663, 63463, 262111, 1048573, 4194271],0,156121850809942093475970427600968781538266937890875257057615558832291840,78096637868114995080467182753591467183508974798751279110779908746311165⟩
private def qstop175 (s : State) := decide (s ∈ [qstate173,qstate174])
private theorem qsaved175 (s : State) (h : qstop175 s=true) : QuickCertified s := by
  simp only [qstop175, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked173
  · subst s; exact qchecked174
theorem qchecked175 : QuickCertified qstate175 := quickReplay qstop175 qsaved175 44 qstate175 (by decide +kernel)

def qstate176 : State := ⟨1048573,[37, 43, 127, 751, 1663, 63463, 131071, 262111, 1048573],0,37222633822971446171342828410024142816266312220779972557243678720,18619835930514503016249351258798362619751793529495657078615070115⟩
private def qstop176 (s : State) := decide (s ∈ [qstate163,qstate165,qstate167,qstate175])
private theorem qsaved176 (s : State) (h : qstop176 s=true) : QuickCertified s := by
  simp only [qstop176, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked163
  · subst s; exact qchecked165
  · subst s; exact qchecked167
  · subst s; exact qchecked175
theorem qchecked176 : QuickCertified qstate176 := quickReplay qstop176 qsaved176 44 qstate176 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked176
