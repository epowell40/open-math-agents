import DayFastP269

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate810 : State := ⟨524221,[13183, 48767, 100447, 131071, 253951, 524221],0,37332731755510892362858096492638843757032915812798458830520320,18674951473171999786027651786692121295055860145270293674458665⟩
theorem qchecked810 : QuickCertified qstate810 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate810 (by decide +kernel)

def qstate811 : State := ⟨131071,[31, 8191, 13183, 48767, 100447, 131071],0,1069882256678351737822157120768459033479741440,535192344735217686121351542064818036270747965⟩
private def qstop811 (s : State) := decide (s ∈ [qstate810])
private theorem qsaved811 (s : State) (h : qstop811 s=true) : QuickCertified s := by
  simp only [qstop811, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked810
theorem qchecked811 : QuickCertified qstate811 := quickReplay qstop811 qsaved811 44 qstate811 (by decide +kernel)

def qstate812 : State := ⟨48767,[31, 43, 73, 8191, 13183, 48767],0,81261486920428734656780616062730240,40650539096458185248782214321980445⟩
private def qstop812 (s : State) := decide (s ∈ [qstate807,qstate809,qstate811])
private theorem qsaved812 (s : State) (h : qstop812 s=true) : QuickCertified s := by
  simp only [qstop812, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked807
  · subst s; exact qchecked809
  · subst s; exact qchecked811
theorem qchecked812 : QuickCertified qstate812 := quickReplay qstop812 qsaved812 44 qstate812 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked812
