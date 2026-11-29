import DayFastP255

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate768 : State := ⟨8126431,[43, 127, 8191, 13183, 524287, 1793983, 4194271, 8126431],0,49843719981592803376137183129584591346898033426427489307992287787089920,24933265037230733705361065775180459797907177991396497894471651361424285⟩
theorem qchecked768 : QuickCertified qstate768 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate768 (by decide +kernel)

def qstate769 : State := ⟨4194271,[43, 127, 8191, 13183, 253951, 524287, 1793983, 4194271],0,6133530678850546386918291216807645882830008720484892915856834560,3068169167649455671913176371666782108641195377330650797929823235⟩
private def qstop769 (s : State) := decide (s ∈ [qstate767,qstate768])
private theorem qsaved769 (s : State) (h : qstop769 s=true) : QuickCertified s := by
  simp only [qstop769, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked767
  · subst s; exact qchecked768
theorem qchecked769 : QuickCertified qstate769 := quickReplay qstop769 qsaved769 44 qstate769 (by decide +kernel)

def qstate770 : State := ⟨1793983,[43, 127, 8191, 13183, 131071, 253951, 524287, 1793983],0,1462358826239820971772524818802320374746799616354135572480,731514288811918846424843881491391974586571868467881736285⟩
private def qstop770 (s : State) := decide (s ∈ [qstate766,qstate769])
private theorem qsaved770 (s : State) (h : qstop770 s=true) : QuickCertified s := by
  simp only [qstop770, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked766
  · subst s; exact qchecked769
theorem qchecked770 : QuickCertified qstate770 := quickReplay qstop770 qsaved770 44 qstate770 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked770
