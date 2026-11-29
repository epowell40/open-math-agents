import DayFastP326
import DayFastP328

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate987 : State := ⟨1951,[11, 73, 127, 191, 823, 1951],0,6713669348246361537312278446080,3358465898081600560690530489395⟩
private def qstop987 (s : State) := decide (s ∈ [qstate978,qstate979,qstate984,qstate985,qstate986])
private theorem qsaved987 (s : State) (h : qstop987 s=true) : QuickCertified s := by
  simp only [qstop987, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst s; exact qchecked978
  · subst s; exact qchecked979
  · subst s; exact qchecked984
  · subst s; exact qchecked985
  · subst s; exact qchecked986
theorem qchecked987 : QuickCertified qstate987 := quickReplay qstop987 qsaved987 44 qstate987 (by decide +kernel)

def qstate988 : State := ⟨8191,[73, 127, 191, 823, 2683, 8191],0,75622771538647016356285504416645120,37830429503481847712347048101105185⟩
theorem qchecked988 : QuickCertified qstate988 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate988 (by decide +kernel)

def qstate989 : State := ⟨15493,[823, 4201, 8191, 9343, 15493],0,17140461382725904554249276939049334955048960,8574230425115379243390596875010645971191305⟩
theorem qchecked989 : QuickCertified qstate989 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate989 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked989
