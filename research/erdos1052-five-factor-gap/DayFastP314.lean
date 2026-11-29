import DayFastP313

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate942 : State := ⟨524287,[31, 103, 5503, 18541, 131071, 524287],1,108200066411645604553211682925612766330880,54124944045911848953231140065833967792345⟩
private def qstop942 (s : State) := decide (s ∈ [qstate940,qstate941])
private theorem qsaved942 (s : State) (h : qstop942 s=true) : QuickCertified s := by
  simp only [qstop942, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked940
  · subst s; exact qchecked941
theorem qchecked942 : QuickCertified qstate942 := quickReplay qstop942 qsaved942 44 qstate942 (by decide +kernel)

def qstate943 : State := ⟨4194271,[103, 5503, 253951, 2373247, 4194271],1,521685735497683062485739433944472423689207445318533120,260962273120743172139732932564648766878974083101780345⟩
theorem qchecked943 : QuickCertified qstate943 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate943 (by decide +kernel)

def qstate944 : State := ⟨253951,[103, 5503, 18541, 131071, 253951],1,52409407168140839705461908917093683691520,26216716541518977112768390692232693076185⟩
private def qstop944 (s : State) := decide (s ∈ [qstate943])
private theorem qsaved944 (s : State) (h : qstop944 s=true) : QuickCertified s := by
  simp only [qstop944, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked943
theorem qchecked944 : QuickCertified qstate944 := quickReplay qstop944 qsaved944 44 qstate944 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked944
