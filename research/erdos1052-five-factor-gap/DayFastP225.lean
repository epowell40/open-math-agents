import DayFastP155
import DayFastP192
import DayFastP209
import DayFastP210
import DayFastP212
import DayFastP213
import DayFastP214
import DayFastP219
import DayFastP224

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate675 : State := ⟨196583,[31, 43, 103, 127, 9343, 131071, 196583],0,30429411187664432346251495657057801994240,15221762363787804951999879445929779043755⟩
private def qstop675 (s : State) := decide (s ∈ [qstate673,qstate674])
private theorem qsaved675 (s : State) (h : qstop675 s=true) : QuickCertified s := by
  simp only [qstop675, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked673
  · subst s; exact qchecked674
theorem qchecked675 : QuickCertified qstate675 := quickReplay qstop675 qsaved675 44 qstate675 (by decide +kernel)

def qstate676 : State := ⟨131071,[31, 43, 103, 127, 8191, 9343, 131071],1,154790884241161194940847147565711360,77431732976848481058890542142147485⟩
private def qstop676 (s : State) := decide (s ∈ [qstate467,qstate578,qstate628,qstate629,qstate630,qstate636,qstate637,qstate638,qstate640,qstate641,qstate643,qstate659,qstate675])
private theorem qsaved676 (s : State) (h : qstop676 s=true) : QuickCertified s := by
  simp only [qstop676, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst s; exact qchecked467
  · subst s; exact qchecked578
  · subst s; exact qchecked628
  · subst s; exact qchecked629
  · subst s; exact qchecked630
  · subst s; exact qchecked636
  · subst s; exact qchecked637
  · subst s; exact qchecked638
  · subst s; exact qchecked640
  · subst s; exact qchecked641
  · subst s; exact qchecked643
  · subst s; exact qchecked659
  · subst s; exact qchecked675
theorem qchecked676 : QuickCertified qstate676 := quickReplay qstop676 qsaved676 44 qstate676 (by decide +kernel)

def qstate677 : State := ⟨2096893,[43, 103, 127, 9343, 63487, 524287, 2096893],1,86421219662510558989869872830376725372478274813296640,43230375948746161909312765307475301521419767704247465⟩
theorem qchecked677 : QuickCertified qstate677 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate677 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked677
