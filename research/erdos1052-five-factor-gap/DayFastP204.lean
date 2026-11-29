import DayFastP203

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate612 : State := ⟨67108351,[43, 127, 210943, 2096893, 3587707, 8126431, 67108351],0,31991803131627285112077813931180774491353388694744462173813029222935017595550312693760,16003215782623830680176750439433417748578843189184284714016205812082434134147698812595⟩
theorem qchecked612 : QuickCertified qstate612 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate612 (by decide +kernel)

def qstate613 : State := ⟨3587707,[43, 127, 131071, 210943, 253951, 2096893, 3587707],0,58662725833539017934961139554664975508345516418571909301137003344035840,29344778897299806274268288396679800099838677906140843109119428710118995⟩
private def qstop613 (s : State) := decide (s ∈ [qstate612])
private theorem qsaved613 (s : State) (h : qstop613 s=true) : QuickCertified s := by
  simp only [qstop613, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked612
theorem qchecked613 : QuickCertified qstate613 := quickReplay qstop613 qsaved613 44 qstate613 (by decide +kernel)

def qstate614 : State := ⟨1048447,[43, 127, 131071, 210943, 253951, 896927, 1048447],0,7797738611698800014100341658463510490406779418639775825920,3900655571529916644953246415875423448046650751751034453245⟩
private def qstop614 (s : State) := decide (s ∈ [qstate611,qstate613])
private theorem qsaved614 (s : State) (h : qstop614 s=true) : QuickCertified s := by
  simp only [qstop614, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked611
  · subst s; exact qchecked613
theorem qchecked614 : QuickCertified qstate614 := quickReplay qstop614 qsaved614 44 qstate614 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked614
