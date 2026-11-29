import DayFastP061
import DayFastP065

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate198 : State := ⟨253951,[1663, 5503, 6007, 8191, 75181, 131071, 253951],0,3068521606613133223397414466827220558388888064060093890560,1534976174426753991944797647543653937497793458062360950455⟩
private def qstop198 (s : State) := decide (s ∈ [qstate197])
private theorem qsaved198 (s : State) (h : qstop198 s=true) : QuickCertified s := by
  simp only [qstop198, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked197
theorem qchecked198 : QuickCertified qstate198 := quickReplay qstop198 qsaved198 44 qstate198 (by decide +kernel)

def qstate199 : State := ⟨37591,[31, 1663, 5503, 6007, 8191, 37591],0,1226178642165621223431521652041530547896320,613390436583077182387665873972017620963955⟩
private def qstop199 (s : State) := decide (s ∈ [qstate185,qstate198])
private theorem qsaved199 (s : State) (h : qstop199 s=true) : QuickCertified s := by
  simp only [qstop199, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked185
  · subst s; exact qchecked198
theorem qchecked199 : QuickCertified qstate199 := quickReplay qstop199 qsaved199 44 qstate199 (by decide +kernel)

def qstate200 : State := ⟨253951,[1663, 5503, 6007, 131071, 150343, 253951],0,3519416771416587136794721968670894658245735808227250012160,1760521318941385272713771872432799210516109874385998055465⟩
theorem qchecked200 : QuickCertified qstate200 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate200 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked200
