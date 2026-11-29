import DayFastP070

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate213 : State := ⟨9621943,[43, 1663, 6007, 16381, 524287, 4194271, 8126431, 9621943],0,17746453594177530548201590568943652913304691882768552948323074880530356519299363399763985694720,8877284917958400835652908933999117748836181221013297537551827385892379528205006437158173814315⟩
private def qstop213 (s : State) := decide (s ∈ [qstate211,qstate212])
private theorem qsaved213 (s : State) (h : qstop213 s=true) : QuickCertified s := by
  simp only [qstop213, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked211
  · subst s; exact qchecked212
theorem qchecked213 : QuickCertified qstate213 := quickReplay qstop213 qsaved213 44 qstate213 (by decide +kernel)

def qstate214 : State := ⟨8126431,[43, 1663, 6007, 16381, 524287, 1202743, 4194271, 8126431],0,1844372986807814569301337709816608048571545613107762105903243136785077580923289867386880,922608346147799964690386228020589786162335530465447315324132286575838115877947566012205⟩
private def qstop214 (s : State) := decide (s ∈ [qstate213])
private theorem qsaved214 (s : State) (h : qstop214 s=true) : QuickCertified s := by
  simp only [qstop214, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked213
theorem qchecked214 : QuickCertified qstate214 := quickReplay qstop214 qsaved214 44 qstate214 (by decide +kernel)

def qstate215 : State := ⟨9621943,[43, 1663, 6007, 16381, 253951, 524287, 4194271, 9621943],0,2183794018602202116279517329246544229165357180465984696398502427698940509106501278760960,1092396516743746527307363950299844759505886559673403679616774865361236627518895618157365⟩
theorem qchecked215 : QuickCertified qstate215 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate215 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked215
