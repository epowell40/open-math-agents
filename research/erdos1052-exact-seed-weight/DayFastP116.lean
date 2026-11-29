import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate348 : State := ⟨131071,[37, 823, 1531, 5503, 15607, 16381, 131071],0,144395004764049042222674550977979730420226454705930240,72231445663124148017050043122582211119873940831691905⟩
theorem qchecked348 : QuickCertified qstate348 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate348 (by decide +kernel)

def qstate349 : State := ⟨8191,[37, 823, 1531, 1951, 5503, 8191],0,4308519522490733707664141741795385016320,2155558697353192978147746434943465677165⟩
private def qstop349 (s : State) := decide (s ∈ [qstate348])
private theorem qsaved349 (s : State) (h : qstop349 s=true) : QuickCertified s := by
  simp only [qstop349, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked348
theorem qchecked349 : QuickCertified qstate349 := quickReplay qstop349 qsaved349 44 qstate349 (by decide +kernel)

def qstate350 : State := ⟨1685503,[1531, 1951, 3181, 131071, 1048447, 1048573, 1685503],0,317179731506495584780935145344495868403192756518637194186465770209280,158662536832648872974816758477735122946401324733245473319888299421755⟩
theorem qchecked350 : QuickCertified qstate350 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate350 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked350
