import DayFastP137

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate414 : State := ⟨2096893,[73, 1663, 1951, 131071, 264127, 524287, 2096893],0,314949910241029514958644596335413622051494048942003198393057280,157547003092834809610706952189967888578603273942103811532778355⟩
theorem qchecked414 : QuickCertified qstate414 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate414 (by decide +kernel)

def qstate415 : State := ⟨524287,[73, 1663, 1951, 8191, 131071, 264127, 524287],0,143257746849739437109825738732211127992307878461440,71661747606540524855751163045384930211122890727505⟩
private def qstop415 (s : State) := decide (s ∈ [qstate414])
private theorem qsaved415 (s : State) (h : qstop415 s=true) : QuickCertified s := by
  simp only [qstop415, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked414
theorem qchecked415 : QuickCertified qstate415 := quickReplay qstop415 qsaved415 44 qstate415 (by decide +kernel)

def qstate416 : State := ⟨131071,[73, 1663, 1951, 4127, 8191, 131071],0,1034507767422044403634940063836494888960,517494224470447323553650571822199497745⟩
private def qstop416 (s : State) := decide (s ∈ [qstate413,qstate415])
private theorem qsaved416 (s : State) (h : qstop416 s=true) : QuickCertified s := by
  simp only [qstop416, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked413
  · subst s; exact qchecked415
theorem qchecked416 : QuickCertified qstate416 := quickReplay qstop416 qsaved416 44 qstate416 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked416
