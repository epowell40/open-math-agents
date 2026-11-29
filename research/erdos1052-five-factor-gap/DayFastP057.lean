import DayFastP056

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate171 : State := ⟨54493183,[37, 43, 127, 63463, 262111, 1048573, 33554167, 49217527, 54493183],0,86437466204022979982312802666762750357016055421632938591347697249456770696335819421269196204492718080,43238495456532377145971244492100430398118430177347318443457397421764170307503822392814143758161992205⟩
theorem qchecked171 : QuickCertified qstate171 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate171 (by decide +kernel)

def qstate172 : State := ⟨33554167,[37, 43, 127, 1663, 63463, 262111, 1048573, 6152191, 33554167],0,32228496561941279040701040097335806667376400419961499859420512448470431928452948951040,16121617363941816371478785847886497388566224887547958473249677498401961407555957900005⟩
private def qstop172 (s : State) := decide (s ∈ [qstate171])
private theorem qsaved172 (s : State) (h : qstop172 s=true) : QuickCertified s := by
  simp only [qstop172, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked171
theorem qchecked172 : QuickCertified qstate172 := quickReplay qstop172 qsaved172 44 qstate172 (by decide +kernel)

def qstate173 : State := ⟨6152191,[37, 43, 127, 1663, 63463, 262111, 1048573, 4194271, 6152191],0,960491601578119267946117456923259330029473549156739629467805980123555199713280,480465432622476259699094477532000642083179263176104430583828157569876832512515⟩
private def qstop173 (s : State) := decide (s ∈ [qstate168,qstate169,qstate170,qstate172])
private theorem qsaved173 (s : State) (h : qstop173 s=true) : QuickCertified s := by
  simp only [qstop173, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked168
  · subst s; exact qchecked169
  · subst s; exact qchecked170
  · subst s; exact qchecked172
theorem qchecked173 : QuickCertified qstate173 := quickReplay qstop173 qsaved173 44 qstate173 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked173
