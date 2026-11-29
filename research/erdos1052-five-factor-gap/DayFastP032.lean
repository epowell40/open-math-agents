import DayFastP031

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate96 : State := ⟨15607,[43, 47, 103, 127, 1213, 8191, 15607],0,3007942786386136960135879594149748408320,1504718698992481684560372914511621605105⟩
private def qstop96 (s : State) := decide (s ∈ [qstate94,qstate95])
private theorem qsaved96 (s : State) (h : qstop96 s=true) : QuickCertified s := by
  simp only [qstop96, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked94
  · subst s; exact qchecked95
theorem qchecked96 : QuickCertified qstate96 := quickReplay qstop96 qsaved96 44 qstate96 (by decide +kernel)

def qstate97 : State := ⟨26161,[43, 47, 1213, 1951, 16381, 26161],0,82596221048483192875762987953372062401167360,41317176813699713909323401357770084319823115⟩
theorem qchecked97 : QuickCertified qstate97 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate97 (by decide +kernel)

def qstate98 : State := ⟨16381,[43, 47, 103, 127, 1213, 1951, 16381],0,3157106530406054310670552249574652641280,1579342410981985165296563638919387038715⟩
private def qstop98 (s : State) := decide (s ∈ [qstate97])
private theorem qsaved98 (s : State) (h : qstop98 s=true) : QuickCertified s := by
  simp only [qstop98, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked97
theorem qchecked98 : QuickCertified qstate98 := quickReplay qstop98 qsaved98 44 qstate98 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked98
