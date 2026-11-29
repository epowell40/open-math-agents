import DayFastP043
import DayFastP044

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate135 : State := ⟨8263,[73, 103, 127, 991, 8263],0,142667076468000958498270441635840,71372387160699648532641717880295⟩
private def qstop135 (s : State) := decide (s ∈ [qstate131,qstate132,qstate133,qstate134])
private theorem qsaved135 (s : State) (h : qstop135 s=true) : QuickCertified s := by
  simp only [qstop135, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked131
  · subst s; exact qchecked132
  · subst s; exact qchecked133
  · subst s; exact qchecked134
theorem qchecked135 : QuickCertified qstate135 := quickReplay qstop135 qsaved135 44 qstate135 (by decide +kernel)

def qstate136 : State := ⟨1033,[73, 103, 127, 991, 1033],0,17263683018877173099984322560,8637587699467463213438426465⟩
private def qstop136 (s : State) := decide (s ∈ [qstate129,qstate130,qstate135])
private theorem qsaved136 (s : State) (h : qstop136 s=true) : QuickCertified s := by
  simp only [qstop136, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked129
  · subst s; exact qchecked130
  · subst s; exact qchecked135
theorem qchecked136 : QuickCertified qstate136 := quickReplay qstop136 qsaved136 44 qstate136 (by decide +kernel)

def qstate137 : State := ⟨1015423,[11, 127, 6007, 8191, 9343, 13183, 524287, 1015423],0,1286175332060235767900446115528426782121369979907610310082560,643382627470761969352823849832980431678840008738855209056115⟩
theorem qchecked137 : QuickCertified qstate137 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate137 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked137
