import DayFastP073

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate222 : State := ⟨33554167,[43, 1663, 6007, 16381, 150343, 1048573, 8126431, 33554167],0,53953685155618097864072699697184332715854954262091261566145508575482504974408978706398330224640,26989178987901578899223114550122075847587963062397625497032244270881154265412709311562922758585⟩
theorem qchecked222 : QuickCertified qstate222 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate222 (by decide +kernel)

def qstate223 : State := ⟨8126431,[43, 1663, 6007, 16381, 150343, 1048573, 4194271, 8126431],0,1607957770123166155217220695121522092750294218652396970955903557956868576637304155668480,804346565596504866272588872497477760290933852191819439208019804839177031735364174338255⟩
private def qstop223 (s : State) := decide (s ∈ [qstate221,qstate222])
private theorem qsaved223 (s : State) (h : qstop223 s=true) : QuickCertified s := by
  simp only [qstop223, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked221
  · subst s; exact qchecked222
theorem qchecked223 : QuickCertified qstate223 := quickReplay qstop223 qsaved223 44 qstate223 (by decide +kernel)

def qstate224 : State := ⟨1048573,[43, 1663, 6007, 16381, 131071, 150343, 253951, 1048573],0,47175677060798935004620223064929623850772190171014746818090299622026117120,23598634395136064820605808217766748644751050390201471211199418262288554255⟩
private def qstop224 (s : State) := decide (s ∈ [qstate220,qstate223])
private theorem qsaved224 (s : State) (h : qstop224 s=true) : QuickCertified s := by
  simp only [qstop224, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked220
  · subst s; exact qchecked223
theorem qchecked224 : QuickCertified qstate224 := quickReplay qstop224 qsaved224 44 qstate224 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked224
