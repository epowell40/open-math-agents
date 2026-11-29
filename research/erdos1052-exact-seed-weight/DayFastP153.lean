import DayFastP150
import DayFastP151
import DayFastP152

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate459 : State := ⟨195071,[73, 103, 8191, 85303, 131071, 195071],0,2939659442676878590839269706255622746490798080,1470513632083668765217305977057181102440763005⟩
private def qstop459 (s : State) := decide (s ∈ [qstate457,qstate458])
private theorem qsaved459 (s : State) (h : qstop459 s=true) : QuickCertified s := by
  simp only [qstop459, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked457
  · subst s; exact qchecked458
theorem qchecked459 : QuickCertified qstate459 := quickReplay qstop459 qsaved459 44 qstate459 (by decide +kernel)

def qstate460 : State := ⟨131071,[73, 103, 127, 8191, 85303, 131071],1,15069612464509917316884379645749378416640,7538350816285705026463728473515699937155⟩
private def qstop460 (s : State) := decide (s ∈ [qstate451,qstate453,qstate456,qstate459])
private theorem qsaved460 (s : State) (h : qstop460 s=true) : QuickCertified s := by
  simp only [qstop460, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked451
  · subst s; exact qchecked453
  · subst s; exact qchecked456
  · subst s; exact qchecked459
theorem qchecked460 : QuickCertified qstate460 := quickReplay qstop460 qsaved460 44 qstate460 (by decide +kernel)

def qstate461 : State := ⟨149503,[103, 127, 8191, 85303, 149503],1,17188776717331624439571245533432884756480,8598439487660594323469011436366684374915⟩
theorem qchecked461 : QuickCertified qstate461 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate461 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked461
