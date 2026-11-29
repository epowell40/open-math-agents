import DayFastP253
import DayFastP254

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate765 : State := ⟨1048447,[43, 127, 13183, 28031, 131071, 253951, 524287, 1048447],0,854638161016758130626003409854076286222470526028805570560,427514620574436813937249289997734338385239723999360753565⟩
private def qstop765 (s : State) := decide (s ∈ [qstate760,qstate761,qstate762,qstate764])
private theorem qsaved765 (s : State) (h : qstop765 s=true) : QuickCertified s := by
  simp only [qstop765, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked760
  · subst s; exact qchecked761
  · subst s; exact qchecked762
  · subst s; exact qchecked764
theorem qchecked765 : QuickCertified qstate765 := quickReplay qstop765 qsaved765 44 qstate765 (by decide +kernel)

def qstate766 : State := ⟨3348481,[43, 8191, 131071, 253951, 524287, 1793983, 3348481],0,4896682207205168207202807450312831333072913072968728590008975360,2449461697315222830795507665140177690455618756699201104197333085⟩
theorem qchecked766 : QuickCertified qstate766 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate766 (by decide +kernel)

def qstate767 : State := ⟨14351863,[127, 8191, 524287, 4194271, 4534951, 8126431, 14351863],0,3244079230285666827742898011740191470044164997776974972494303334666697115891935477760,1622781441843716247269131657886387243850746244301082336403642184639175649863714470205⟩
theorem qchecked767 : QuickCertified qstate767 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate767 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked767
