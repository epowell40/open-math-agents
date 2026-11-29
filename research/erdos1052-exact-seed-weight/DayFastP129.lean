import DayFastP128

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate387 : State := ⟨3405823,[73, 5503, 15607, 131071, 524287, 2096893, 3405823],1,84515281156681518143851486932764873733471846368154817719515542978560,42276974113382877352757807699694694885976021571277694016891643632085⟩
private def qstop387 (s : State) := decide (s ∈ [qstate385,qstate386])
private theorem qsaved387 (s : State) (h : qstop387 s=true) : QuickCertified s := by
  simp only [qstop387, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked385
  · subst s; exact qchecked386
theorem qchecked387 : QuickCertified qstate387 := quickReplay qstop387 qsaved387 44 qstate387 (by decide +kernel)

def qstate388 : State := ⟨4194271,[73, 1663, 5503, 15607, 524287, 2096893, 4194271],1,104080562391831434762409409235609823785326672197463357949814169927680,52064093316508965491521092804413549269617808668208672312660443901045⟩
theorem qchecked388 : QuickCertified qstate388 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate388 (by decide +kernel)

def qstate389 : State := ⟨2096893,[73, 1663, 5503, 15607, 131071, 524287, 2096893],1,24814929120436498816101914524286890260175466015905348520509440,12413144815036740709296345611529047424359992157924147560484395⟩
private def qstop389 (s : State) := decide (s ∈ [qstate387,qstate388])
private theorem qsaved389 (s : State) (h : qstop389 s=true) : QuickCertified s := by
  simp only [qstop389, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked387
  · subst s; exact qchecked388
theorem qchecked389 : QuickCertified qstate389 := quickReplay qstop389 qsaved389 44 qstate389 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked389
