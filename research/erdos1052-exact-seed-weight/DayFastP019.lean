import DayFastP015
import DayFastP018

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate57 : State := ⟨8999383,[61, 607, 16381, 524287, 4194271, 6152191, 8999383],0,418271831012803310262673581846809434299627079918052398189877467010826240,209231582777038240092275347633868471323213409458090440238156548082337105⟩
theorem qchecked57 : QuickCertified qstate57 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate57 (by decide +kernel)

def qstate58 : State := ⟨6152191,[43, 61, 607, 16381, 26161, 524287, 4194271, 6152191],0,46477829039499071298954859782270590331474585362515078608700047360,23249547527540303606622292620935065362060200066836853175173958935⟩
private def qstop58 (s : State) := decide (s ∈ [qstate54,qstate55,qstate56,qstate57])
private theorem qsaved58 (s : State) (h : qstop58 s=true) : QuickCertified s := by
  simp only [qstop58, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked54
  · subst s; exact qchecked55
  · subst s; exact qchecked56
  · subst s; exact qchecked57
theorem qchecked58 : QuickCertified qstate58 := quickReplay qstop58 qsaved58 44 qstate58 (by decide +kernel)

def qstate59 : State := ⟨4194271,[43, 61, 607, 751, 16381, 26161, 524287, 4194271],0,7554677916342511953293209929448006553026073529973557166080,3779067900775561683085309383426988102622334070388395479785⟩
private def qstop59 (s : State) := decide (s ∈ [qstate46,qstate58])
private theorem qsaved59 (s : State) (h : qstop59 s=true) : QuickCertified s := by
  simp only [qstop59, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked46
  · subst s; exact qchecked58
theorem qchecked59 : QuickCertified qstate59 := quickReplay qstop59 qsaved59 44 qstate59 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked59
