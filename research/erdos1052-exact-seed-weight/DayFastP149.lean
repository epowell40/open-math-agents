import DayFastP148

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate447 : State := ⟨85303,[103, 8191, 74167, 85303],1,8527244699613735561818547588851470172160,4265603108173904866047679118151527929435⟩
theorem qchecked447 : QuickCertified qstate447 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate447 (by decide +kernel)

def qstate448 : State := ⟨74167,[103, 8191, 10663, 74167],1,99963011108667067919658487161815040,50005311749573929006572794839003645⟩
private def qstop448 (s : State) := decide (s ∈ [qstate445,qstate446,qstate447])
private theorem qsaved448 (s : State) (h : qstop448 s=true) : QuickCertified s := by
  simp only [qstop448, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked445
  · subst s; exact qchecked446
  · subst s; exact qchecked447
theorem qchecked448 : QuickCertified qstate448 := quickReplay qstop448 qsaved448 44 qstate448 (by decide +kernel)

def qstate449 : State := ⟨1048447,[127, 85303, 131071, 149503, 210943, 1048447],1,498274852205445294335935207937600026346306786116207902720,249251540778855485571356753600447842283420973949966720765⟩
theorem qchecked449 : QuickCertified qstate449 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate449 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked449
