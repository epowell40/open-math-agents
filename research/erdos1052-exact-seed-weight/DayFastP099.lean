import DayFastP098

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate297 : State := ⟨131071,[43, 47, 7621, 7933, 8191, 131071],0,20143962460751752066795660742644664893440,10076634905668931224789885849709518902965⟩
private def qstop297 (s : State) := decide (s ∈ [qstate296])
private theorem qsaved297 (s : State) (h : qstop297 s=true) : QuickCertified s := by
  simp only [qstop297, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked296
theorem qchecked297 : QuickCertified qstate297 := quickReplay qstop297 qsaved297 44 qstate297 (by decide +kernel)

def qstate298 : State := ⟨487741,[43, 47, 7933, 8191, 487741],0,18280457978552789949235106851351824798559764480,9144465677519661006375915685630832167817544065⟩
theorem qchecked298 : QuickCertified qstate298 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate298 (by decide +kernel)

def qstate299 : State := ⟨243871,[43, 47, 7933, 8191, 243871],0,37479769998386011352795344365159909949440,18748609769364603357880341586273928514965⟩
private def qstop299 (s : State) := decide (s ∈ [qstate298])
private theorem qsaved299 (s : State) (h : qstop299 s=true) : QuickCertified s := by
  simp only [qstop299, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked298
theorem qchecked299 : QuickCertified qstate299 := quickReplay qstop299 qsaved299 44 qstate299 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked299
