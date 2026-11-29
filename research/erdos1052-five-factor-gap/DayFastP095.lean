import DayFastP094

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate285 : State := ⟨262111,[37, 47, 3967, 5503, 13183, 262111],0,48337742116983743251434469897935708487680,24180123073997152135314149765513839427045⟩
theorem qchecked285 : QuickCertified qstate285 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate285 (by decide +kernel)

def qstate286 : State := ⟨13183,[37, 47, 3967, 5503, 8191, 13183],0,184416364443382001783338686889328640,92251462449104204460378045047761595⟩
private def qstop286 (s : State) := decide (s ∈ [qstate283,qstate284,qstate285])
private theorem qsaved286 (s : State) (h : qstop286 s=true) : QuickCertified s := by
  simp only [qstop286, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked283
  · subst s; exact qchecked284
  · subst s; exact qchecked285
theorem qchecked286 : QuickCertified qstate286 := quickReplay qstop286 qsaved286 44 qstate286 (by decide +kernel)

def qstate287 : State := ⟨524287,[47, 5503, 16381, 121951, 126943, 131071, 524287],0,243781156598485021605298667019474708001316427654978600960,121946472901121053309382669623306032281537835940520286065⟩
theorem qchecked287 : QuickCertified qstate287 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate287 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked287
