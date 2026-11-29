import DayFastP010

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate33 : State := ⟨90166183,[61, 751, 26161, 131071, 155383, 524287, 90166183],0,7842743318787105412189886895614696088577412933702017498151876359618560,3923164711081079555427607595704299723698428988111108970430632296170595⟩
theorem qchecked33 : QuickCertified qstate33 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate33 (by decide +kernel)

def qstate34 : State := ⟨155383,[43, 61, 751, 8191, 26161, 131071, 155383],0,632947209701122209592793368184226237509827968368640,316620128140804311153324244466602852440278741682245⟩
private def qstop34 (s : State) := decide (s ∈ [qstate32,qstate33])
private theorem qsaved34 (s : State) (h : qstop34 s=true) : QuickCertified s := by
  simp only [qstop34, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked32
  · subst s; exact qchecked33
theorem qchecked34 : QuickCertified qstate34 := quickReplay qstop34 qsaved34 44 qstate34 (by decide +kernel)

def qstate35 : State := ⟨131071,[43, 61, 751, 8191, 19423, 26161, 131071],0,4073438769121159254445717501056905714293800960,2037675473770002581706649018661004437038020515⟩
private def qstop35 (s : State) := decide (s ∈ [qstate34])
private theorem qsaved35 (s : State) (h : qstop35 s=true) : QuickCertified s := by
  simp only [qstop35, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked34
theorem qchecked35 : QuickCertified qstate35 := quickReplay qstop35 qsaved35 44 qstate35 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked35
