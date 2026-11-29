import DayFastP099

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate300 : State := ⟨8191,[43, 47, 7621, 7933, 8191],0,153686237035764709982266698781163520,76879209784536100470660068586563915⟩
private def qstop300 (s : State) := decide (s ∈ [qstate297,qstate299])
private theorem qsaved300 (s : State) (h : qstop300 s=true) : QuickCertified s := by
  simp only [qstop300, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked297
  · subst s; exact qchecked299
theorem qchecked300 : QuickCertified qstate300 := quickReplay qstop300 qsaved300 44 qstate300 (by decide +kernel)

def qstate301 : State := ⟨27823,[43, 7933, 8191, 13183, 27823],0,7396611216057283962026531678939837890560,3700114443814296689951265344291765857535⟩
theorem qchecked301 : QuickCertified qstate301 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate301 (by decide +kernel)

def qstate302 : State := ⟨16381,[37, 43, 47, 7933, 13183, 16381],0,4354919671558741585175339346046306222080,2178470139960536034147707925272020145645⟩
theorem qchecked302 : QuickCertified qstate302 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate302 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked302
