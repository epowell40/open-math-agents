import DayFastP249
import DayFastP250

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate753 : State := ⟨131071,[31, 73, 127, 8191, 13183, 33023, 131071],0,7212559706870562357230592174310073303040,3607974064094976303379221631742489363555⟩
private def qstop753 (s : State) := decide (s ∈ [qstate748,qstate752])
private theorem qsaved753 (s : State) (h : qstop753 s=true) : QuickCertified s := by
  simp only [qstop753, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked748
  · subst s; exact qchecked752
theorem qchecked753 : QuickCertified qstate753 := quickReplay qstop753 qsaved753 44 qstate753 (by decide +kernel)

def qstate754 : State := ⟨1048447,[73, 127, 13183, 33023, 63487, 524287, 1048447],0,1920383449383074596714288718013255514252870774947840,960632267002920692179623770154950880978861916409315⟩
theorem qchecked754 : QuickCertified qstate754 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate754 (by decide +kernel)

def qstate755 : State := ⟨262111,[127, 13183, 33023, 149503, 253951, 262111],0,547609342988142365469308892245967392736170181918720,273931437326396562062203582084558451561905982904515⟩
theorem qchecked755 : QuickCertified qstate755 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate755 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked755
