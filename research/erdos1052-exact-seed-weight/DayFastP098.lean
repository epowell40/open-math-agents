import DayFastP097

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate294 : State := ⟨1048447,[43, 47, 7621, 131071, 524287, 1015423, 1048447],0,11243697181952219048807176310845888712642111747598518845440,5624424488124988552880161480677606031140249841587187777355⟩
theorem qchecked294 : QuickCertified qstate294 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate294 (by decide +kernel)

def qstate295 : State := ⟨1048447,[43, 47, 7621, 7933, 131071, 524287, 1048447],0,11072908639102699019136022302846779978257468552642560,5538996544420392834198320779298485489436668109336885⟩
theorem qchecked295 : QuickCertified qstate295 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate295 (by decide +kernel)

def qstate296 : State := ⟨524287,[43, 47, 7621, 7933, 8191, 131071, 524287],0,10561237790622614587596163379439686067651870720,5283048684788446945051414882486654537078810955⟩
private def qstop296 (s : State) := decide (s ∈ [qstate293,qstate294,qstate295])
private theorem qsaved296 (s : State) (h : qstop296 s=true) : QuickCertified s := by
  simp only [qstop296, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked293
  · subst s; exact qchecked294
  · subst s; exact qchecked295
theorem qchecked296 : QuickCertified qstate296 := quickReplay qstop296 qsaved296 44 qstate296 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked296
