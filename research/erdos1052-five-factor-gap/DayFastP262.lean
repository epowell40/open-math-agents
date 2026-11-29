import DayFastP253
import DayFastP259
import DayFastP260
import DayFastP261

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate786 : State := ⟨262111,[31, 43, 127, 13183, 28031, 131071, 262111],0,1604725428392671504211918874970600245968240640,802732268357789640441219104178572660039914685⟩
private def qstop786 (s : State) := decide (s ∈ [qstate782,qstate784,qstate785])
private theorem qsaved786 (s : State) (h : qstop786 s=true) : QuickCertified s := by
  simp only [qstop786, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked782
  · subst s; exact qchecked784
  · subst s; exact qchecked785
theorem qchecked786 : QuickCertified qstate786 := quickReplay qstop786 qsaved786 44 qstate786 (by decide +kernel)

def qstate787 : State := ⟨131071,[31, 43, 127, 8191, 13183, 28031, 131071],0,6122289053506407582300386380519015710720,3062566120299375609727249539998598532835⟩
private def qstop787 (s : State) := decide (s ∈ [qstate759,qstate777,qstate778,qstate779,qstate780,qstate781,qstate786])
private theorem qsaved787 (s : State) (h : qstop787 s=true) : QuickCertified s := by
  simp only [qstop787, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h
  · subst s; exact qchecked759
  · subst s; exact qchecked777
  · subst s; exact qchecked778
  · subst s; exact qchecked779
  · subst s; exact qchecked780
  · subst s; exact qchecked781
  · subst s; exact qchecked786
theorem qchecked787 : QuickCertified qstate787 := quickReplay qstop787 qsaved787 44 qstate787 (by decide +kernel)

def qstate788 : State := ⟨507901,[43, 127, 13183, 28031, 262111, 507901],0,1579146305654770869518718914593428249372537630228480,789938177228772646970119488744181202720381840662985⟩
theorem qchecked788 : QuickCertified qstate788 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate788 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked788
