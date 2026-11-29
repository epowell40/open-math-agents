import DayFastP143
import DayFastP144

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate435 : State := ⟨1117,[61, 73, 1117],1,80334642538703046574080,40209729730386952250515⟩
private def qstop435 (s : State) := decide (s ∈ [qstate434])
private theorem qsaved435 (s : State) (h : qstop435 s=true) : QuickCertified s := by
  simp only [qstop435, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked434
theorem qchecked435 : QuickCertified qstate435 := quickReplay qstop435 qsaved435 44 qstate435 (by decide +kernel)

def qstate436 : State := ⟨1951,[13, 43, 73, 1951],1,140262273913728396165120,70232034649941758138545⟩
theorem qchecked436 : QuickCertified qstate436 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate436 (by decide +kernel)

def qstate437 : State := ⟨73,[13, 43, 61, 73],1,71855673111541186560,35997967529442213295⟩
private def qstop437 (s : State) := decide (s ∈ [qstate431,qstate432,qstate435,qstate436])
private theorem qsaved437 (s : State) (h : qstop437 s=true) : QuickCertified s := by
  simp only [qstop437, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked431
  · subst s; exact qchecked432
  · subst s; exact qchecked435
  · subst s; exact qchecked436
theorem qchecked437 : QuickCertified qstate437 := quickReplay qstop437 qsaved437 44 qstate437 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked437
