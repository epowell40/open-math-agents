import DayFastP298

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate897 : State := ⟨524287,[43, 73, 16381, 26161, 63487, 131071, 524287],1,236326257821366738161545220143104118517552895754240,118217365354910581561459385168713530776595899276455⟩
private def qstop897 (s : State) := decide (s ∈ [qstate895,qstate896])
private theorem qsaved897 (s : State) (h : qstop897 s=true) : QuickCertified s := by
  simp only [qstop897, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked895
  · subst s; exact qchecked896
theorem qchecked897 : QuickCertified qstate897 := quickReplay qstop897 qsaved897 44 qstate897 (by decide +kernel)

def qstate898 : State := ⟨63487,[43, 73, 16381, 26161, 63487],1,3438999670053697455464065135210754211840,1720305485252074007809701569595555765415⟩
private def qstop898 (s : State) := decide (s ∈ [qstate897])
private theorem qsaved898 (s : State) (h : qstop898 s=true) : QuickCertified s := by
  simp only [qstop898, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked897
theorem qchecked898 : QuickCertified qstate898 := quickReplay qstop898 qsaved898 44 qstate898 (by decide +kernel)

def qstate899 : State := ⟨253951,[73, 16381, 26161, 66047, 131071, 253951],0,119086278355298082901716146087736059721735638876160,59570384677079875420626436093381481553511750645415⟩
theorem qchecked899 : QuickCertified qstate899 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate899 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked899
