import DayFastP062
import DayFastP064

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate195 : State := ⟨8126431,[1663, 5503, 6007, 75181, 524221, 1048573, 4194271, 8126431],0,7900541019973697379394642503774692302892397695854918459698612523475483152594987552445111992320,3952077027780070513967055931529406094136094952822300982145344754115574620347190400557548587855⟩
private def qstop195 (s : State) := decide (s ∈ [qstate194])
private theorem qsaved195 (s : State) (h : qstop195 s=true) : QuickCertified s := by
  simp only [qstop195, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked194
theorem qchecked195 : QuickCertified qstate195 := quickReplay qstop195 qsaved195 44 qstate195 (by decide +kernel)

def qstate196 : State := ⟨1048573,[1663, 5503, 6007, 75181, 131071, 253951, 524221, 1048573],0,231793010170487948929069055636307681584305453171196938704409578885577191802798080,115949548203557519304758079808357697865600398708643081172767611636653226317523855⟩
private def qstop196 (s : State) := decide (s ∈ [qstate195])
private theorem qsaved196 (s : State) (h : qstop196 s=true) : QuickCertified s := by
  simp only [qstop196, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked195
theorem qchecked196 : QuickCertified qstate196 := quickReplay qstop196 qsaved196 44 qstate196 (by decide +kernel)

def qstate197 : State := ⟨262111,[1663, 5503, 6007, 75181, 131071, 253951, 262111],0,804296335352581575451143100729016435000428228246919329842462720,402334140055170915582642856195314677211484141086183491084710505⟩
private def qstop197 (s : State) := decide (s ∈ [qstate187,qstate192,qstate196])
private theorem qsaved197 (s : State) (h : qstop197 s=true) : QuickCertified s := by
  simp only [qstop197, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked187
  · subst s; exact qchecked192
  · subst s; exact qchecked196
theorem qchecked197 : QuickCertified qstate197 := quickReplay qstop197 qsaved197 44 qstate197 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked197
