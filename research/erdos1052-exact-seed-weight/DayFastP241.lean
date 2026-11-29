import DayFastP239
import DayFastP240

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate723 : State := ⟨131071,[8191, 25111, 52321, 63487, 131071],1,36152703384409714758672042730380556667532041256960,18084721314610920028555329613232107144504940640715⟩
private def qstop723 (s : State) := decide (s ∈ [qstate721,qstate722])
private theorem qsaved723 (s : State) (h : qstop723 s=true) : QuickCertified s := by
  simp only [qstop723, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked721
  · subst s; exact qchecked722
theorem qchecked723 : QuickCertified qstate723 := quickReplay qstop723 qsaved723 44 qstate723 (by decide +kernel)

def qstate724 : State := ⟨52321,[31, 8191, 25111, 52321],1,4344494038100410223808985892128146063360,2173303614507381830755854282826848526795⟩
private def qstop724 (s : State) := decide (s ∈ [qstate720,qstate723])
private theorem qsaved724 (s : State) (h : qstop724 s=true) : QuickCertified s := by
  simp only [qstop724, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked720
  · subst s; exact qchecked723
theorem qchecked724 : QuickCertified qstate724 := quickReplay qstop724 qsaved724 44 qstate724 (by decide +kernel)

def qstate725 : State := ⟨25111,[31, 103, 127, 8191, 25111],1,3173831950364080134609426186240,1587778897118471336709754519195⟩
private def qstop725 (s : State) := decide (s ∈ [qstate719,qstate724])
private theorem qsaved725 (s : State) (h : qstop725 s=true) : QuickCertified s := by
  simp only [qstop725, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked719
  · subst s; exact qchecked724
theorem qchecked725 : QuickCertified qstate725 := quickReplay qstop725 qsaved725 44 qstate725 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked725
