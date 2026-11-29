import DayFastP225
import DayFastP227
import DayFastP228
import DayFastP232
import DayFastP233
import DayFastP234
import DayFastP235

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate708 : State := ⟨9343,[31, 43, 103, 127, 8191, 9343],1,1180960725716867026831414394880,590761747273222002265112360035⟩
private def qstop708 (s : State) := decide (s ∈ [qstate676,qstate681,qstate685,qstate686,qstate696,qstate698,qstate701,qstate703,qstate704,qstate705,qstate706,qstate707])
private theorem qsaved708 (s : State) (h : qstop708 s=true) : QuickCertified s := by
  simp only [qstop708, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst s; exact qchecked676
  · subst s; exact qchecked681
  · subst s; exact qchecked685
  · subst s; exact qchecked686
  · subst s; exact qchecked696
  · subst s; exact qchecked698
  · subst s; exact qchecked701
  · subst s; exact qchecked703
  · subst s; exact qchecked704
  · subst s; exact qchecked705
  · subst s; exact qchecked706
  · subst s; exact qchecked707
theorem qchecked708 : QuickCertified qstate708 := quickReplay qstop708 qsaved708 44 qstate708 (by decide +kernel)

def qstate709 : State := ⟨131071,[43, 8191, 13577, 26161, 131071],0,5884631836829767248905425092798673059840,2943681301200081523595383154945867522315⟩
theorem qchecked709 : QuickCertified qstate709 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate709 (by decide +kernel)

def qstate710 : State := ⟨131071,[31, 8191, 26161, 50221, 131071],1,546586371814983937346439360750666804803665920,273423812945193529245628867236321268526152945⟩
theorem qchecked710 : QuickCertified qstate710 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate710 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked710
