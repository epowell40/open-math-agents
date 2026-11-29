import DayFastP327

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate984 : State := ⟨67231,[73, 127, 823, 1951, 67231],0,451373417621299378876579104486850560,225793020793924087295785055332515245⟩
private def qstop984 (s : State) := decide (s ∈ [qstate982,qstate983])
private theorem qsaved984 (s : State) (h : qstop984 s=true) : QuickCertified s := by
  simp only [qstop984, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked982
  · subst s; exact qchecked983
theorem qchecked984 : QuickCertified qstate984 := quickReplay qstop984 qsaved984 44 qstate984 (by decide +kernel)

def qstate985 : State := ⟨131071,[11, 127, 191, 1951, 120157, 131071],0,105735924160474160771939533261908297646080,52892809052239626245165394770977797651065⟩
theorem qchecked985 : QuickCertified qstate985 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate985 (by decide +kernel)

def qstate986 : State := ⟨131071,[73, 127, 191, 823, 85843, 131071],0,75540493963212968402489865787839810109440,37787872595615787975429920714773563618935⟩
theorem qchecked986 : QuickCertified qstate986 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate986 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked986
