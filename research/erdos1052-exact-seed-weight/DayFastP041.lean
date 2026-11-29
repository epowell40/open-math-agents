import DayFastP038
import DayFastP040

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate123 : State := ⟨487,[11, 13, 47, 73, 487],0,38253347431016835317760,19161801832125646979285⟩
private def qstop123 (s : State) := decide (s ∈ [qstate116,qstate122])
private theorem qsaved123 (s : State) (h : qstop123 s=true) : QuickCertified s := by
  simp only [qstop123, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked116
  · subst s; exact qchecked122
theorem qchecked123 : QuickCertified qstate123 := quickReplay qstop123 qsaved123 44 qstate123 (by decide +kernel)

def qstate124 : State := ⟨73,[11, 13, 47, 61, 73],0,78388007030772203520,39346615671715907555⟩
private def qstop124 (s : State) := decide (s ∈ [qstate114,qstate115,qstate123])
private theorem qsaved124 (s : State) (h : qstop124 s=true) : QuickCertified s := by
  simp only [qstop124, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked114
  · subst s; exact qchecked115
  · subst s; exact qchecked123
theorem qchecked124 : QuickCertified qstate124 := quickReplay qstop124 qsaved124 44 qstate124 (by decide +kernel)

def qstate125 : State := ⟨4198111,[73, 8191, 13183, 131071, 524287, 2029567, 4198111],0,1091711946405063401271297229300717515603354252694544638279680,546105637970244075160112378983201810987277556351935911055105⟩
theorem qchecked125 : QuickCertified qstate125 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate125 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked125
