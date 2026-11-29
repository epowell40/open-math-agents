import DayFastP106

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate321 : State := ⟨3061,[37, 43, 127, 487, 1663, 3061],0,181805757246420997285342594140733440,91036876054925993673839963268729065⟩
private def qstop321 (s : State) := decide (s ∈ [qstate320])
private theorem qsaved321 (s : State) (h : qstop321 s=true) : QuickCertified s := by
  simp only [qstop321, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked320
theorem qchecked321 : QuickCertified qstate321 := quickReplay qstop321 qsaved321 44 qstate321 (by decide +kernel)

def qstate322 : State := ⟨3301,[487, 3061, 3181, 3301],0,1147972684123127732765139642009193021440,574823203436022461201609579882133157655⟩
theorem qchecked322 : QuickCertified qstate322 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate322 (by decide +kernel)

def qstate323 : State := ⟨3061,[13, 37, 43, 127, 487, 3061],0,109258267575974157022441462824960,54742559263334933057029442735255⟩
private def qstop323 (s : State) := decide (s ∈ [qstate322])
private theorem qsaved323 (s : State) (h : qstop323 s=true) : QuickCertified s := by
  simp only [qstop323, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked322
theorem qchecked323 : QuickCertified qstate323 := quickReplay qstop323 qsaved323 44 qstate323 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked323
