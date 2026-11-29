import DayFastP194
import DayFastP206
import DayFastP207
import DayFastP208

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate627 : State := ⟨262111,[31, 43, 127, 9343, 131071, 210943, 262111],1,8558535618094248022463567333176534645163950080,4281237735633337698435994095132897538108057405⟩
private def qstop627 (s : State) := decide (s ∈ [qstate625,qstate626])
private theorem qsaved627 (s : State) (h : qstop627 s=true) : QuickCertified s := by
  simp only [qstop627, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked625
  · subst s; exact qchecked626
theorem qchecked627 : QuickCertified qstate627 := quickReplay qstop627 qsaved627 44 qstate627 (by decide +kernel)

def qstate628 : State := ⟨210943,[31, 43, 127, 8191, 9343, 131071, 210943],1,32652208285367507105602060696101417123840,16333682049335349140005547631091016928355⟩
private def qstop628 (s : State) := decide (s ∈ [qstate582,qstate618,qstate621,qstate627])
private theorem qsaved628 (s : State) (h : qstop628 s=true) : QuickCertified s := by
  simp only [qstop628, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked582
  · subst s; exact qchecked618
  · subst s; exact qchecked621
  · subst s; exact qchecked627
theorem qchecked628 : QuickCertified qstate628 := quickReplay qstop628 qsaved628 44 qstate628 (by decide +kernel)

def qstate629 : State := ⟨524287,[43, 127, 8191, 9343, 131071, 408703, 524287],1,33168374393942596657927418071585388325733662720,16591891307835072282871411182181332310186701085⟩
theorem qchecked629 : QuickCertified qstate629 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate629 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked629
