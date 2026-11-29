import DayFastP110
import DayFastP111
import DayFastP112

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate339 : State := ⟨524287,[37, 43, 61, 191, 13183, 131071, 524221, 524287],0,19773476834587015462734873120960575742313568969687040,9891274507055632762122782177623540496177399298189245⟩
private def qstop339 (s : State) := decide (s ∈ [qstate337,qstate338])
private theorem qsaved339 (s : State) (h : qstop339 s=true) : QuickCertified s := by
  simp only [qstop339, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked337
  · subst s; exact qchecked338
theorem qchecked339 : QuickCertified qstate339 := quickReplay qstop339 qsaved339 44 qstate339 (by decide +kernel)

def qstate340 : State := ⟨131071,[37, 43, 61, 191, 8191, 13183, 131071],0,274480170334336002654271533974814720,137304099311839157985299979933551585⟩
private def qstop340 (s : State) := decide (s ∈ [qstate332,qstate335,qstate336,qstate339])
private theorem qsaved340 (s : State) (h : qstop340 s=true) : QuickCertified s := by
  simp only [qstop340, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked332
  · subst s; exact qchecked335
  · subst s; exact qchecked336
  · subst s; exact qchecked339
theorem qchecked340 : QuickCertified qstate340 := quickReplay qstop340 qsaved340 44 qstate340 (by decide +kernel)

def qstate341 : State := ⟨13183,[37, 43, 61, 191, 8191, 13183],0,2094117510485351582750484725760,1047555136619383067080437167135⟩
private def qstop341 (s : State) := decide (s ∈ [qstate340])
private theorem qsaved341 (s : State) (h : qstop341 s=true) : QuickCertified s := by
  simp only [qstop341, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked340
theorem qchecked341 : QuickCertified qstate341 := quickReplay qstop341 qsaved341 44 qstate341 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked341
