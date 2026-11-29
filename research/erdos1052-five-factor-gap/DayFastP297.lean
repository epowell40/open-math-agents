import DayFastP295
import DayFastP296

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate891 : State := ⟨524287,[43, 16381, 18541, 210943, 253951, 524287],1,1078238551309985742862050066902912540736335086878720,539366186413248341227694047019486064639146393917195⟩
private def qstop891 (s : State) := decide (s ∈ [qstate890])
private theorem qsaved891 (s : State) (h : qstop891 s=true) : QuickCertified s := by
  simp only [qstop891, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked890
theorem qchecked891 : QuickCertified qstate891 := quickReplay qstop891 qsaved891 44 qstate891 (by decide +kernel)

def qstate892 : State := ⟨253951,[43, 16381, 18541, 210943, 253951],1,2056576826686831937526798375898194390747709440,1028761320447099281934692347930591574155274485⟩
private def qstop892 (s : State) := decide (s ∈ [qstate891])
private theorem qsaved892 (s : State) (h : qstop892 s=true) : QuickCertified s := by
  simp only [qstop892, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked891
theorem qchecked892 : QuickCertified qstate892 := quickReplay qstop892 qsaved892 44 qstate892 (by decide +kernel)

def qstate893 : State := ⟨18541,[31, 43, 103, 16381, 18541],1,38390708176626591960330207630458880,19204348642191416738501787441766645⟩
private def qstop893 (s : State) := decide (s ∈ [qstate887,qstate888,qstate889,qstate892])
private theorem qsaved893 (s : State) (h : qstop893 s=true) : QuickCertified s := by
  simp only [qstop893, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked887
  · subst s; exact qchecked888
  · subst s; exact qchecked889
  · subst s; exact qchecked892
theorem qchecked893 : QuickCertified qstate893 := quickReplay qstop893 qsaved893 44 qstate893 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked893
