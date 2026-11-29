import DayFastP326

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate981 : State := ⟨1075693,[73, 127, 823, 1951, 131071, 1048573, 1075693],0,18817555777981494279800744723832792572830404420007502043760558080,9413084987547732234167678431098811060245755074382430287726675795⟩
private def qstop981 (s : State) := decide (s ∈ [qstate980])
private theorem qsaved981 (s : State) (h : qstop981 s=true) : QuickCertified s := by
  simp only [qstop981, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked980
theorem qchecked981 : QuickCertified qstate981 := quickReplay qstop981 qsaved981 44 qstate981 (by decide +kernel)

def qstate982 : State := ⟨524287,[73, 127, 823, 1951, 67231, 131071, 524287],0,31018145071475695124800327586047840275828572160,15516230264110916081776808182381176461284392365⟩
private def qstop982 (s : State) := decide (s ∈ [qstate981])
private theorem qsaved982 (s : State) (h : qstop982 s=true) : QuickCertified s := by
  simp only [qstop982, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked981
theorem qchecked982 : QuickCertified qstate982 := quickReplay qstop982 qsaved982 44 qstate982 (by decide +kernel)

def qstate983 : State := ⟨249727,[73, 127, 823, 67231, 131071, 249727],0,14774511971301045212032577910248861420444712960,7390649844771330855721917531736442166498821165⟩
theorem qchecked983 : QuickCertified qstate983 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate983 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked983
