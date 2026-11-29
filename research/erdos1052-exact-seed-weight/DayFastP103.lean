import DayFastP101
import DayFastP102

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate309 : State := ⟨8191,[31, 47, 103, 6361, 8191],0,12965701328049835926617189253120,6486140605646239173996338043065⟩
theorem qchecked309 : QuickCertified qstate309 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate309 (by decide +kernel)

def qstate310 : State := ⟨3181,[31, 47, 103, 3181],0,248778247861790079713280,124487010450641062038815⟩
private def qstop310 (s : State) := decide (s ∈ [qstate307,qstate308,qstate309])
private theorem qsaved310 (s : State) (h : qstop310 s=true) : QuickCertified s := by
  simp only [qstop310, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked307
  · subst s; exact qchecked308
  · subst s; exact qchecked309
theorem qchecked310 : QuickCertified qstate310 := quickReplay qstop310 qsaved310 44 qstate310 (by decide +kernel)

def qstate311 : State := ⟨103,[31, 37, 43, 47, 103],0,78182981729035223040,39134552169330733115⟩
private def qstop311 (s : State) := decide (s ∈ [qstate303,qstate305,qstate310])
private theorem qsaved311 (s : State) (h : qstop311 s=true) : QuickCertified s := by
  simp only [qstop311, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked303
  · subst s; exact qchecked305
  · subst s; exact qchecked310
theorem qchecked311 : QuickCertified qstate311 := quickReplay qstop311 qsaved311 44 qstate311 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked311
