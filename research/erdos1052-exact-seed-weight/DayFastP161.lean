import DayFastP160

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate483 : State := ⟨786431,[43, 103, 127, 9343, 131071, 253951, 262111, 524287, 786431],0,4248298431461943328937026658692107364523348634240276234240,2125122001325369352962479937708103109583394820762666557245⟩
private def qstop483 (s : State) := decide (s ∈ [qstate482])
private theorem qsaved483 (s : State) (h : qstop483 s=true) : QuickCertified s := by
  simp only [qstop483, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked482
theorem qchecked483 : QuickCertified qstate483 := quickReplay qstop483 qsaved483 44 qstate483 (by decide +kernel)

def qstate484 : State := ⟨32505727,[103, 127, 9343, 131071, 262111, 524287, 528383, 32505727],0,92781928607264509448112269702130664730213926175199905536687472640,46412179483132026925498622058648687925760199718677229886188016195⟩
theorem qchecked484 : QuickCertified qstate484 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate484 (by decide +kernel)

def qstate485 : State := ⟨528383,[103, 127, 9343, 131071, 253951, 262111, 524287, 528383],0,2854325508638493174129564786308759635539124863630185594880,1427815457969361119826626922038959101753367944014211092285⟩
private def qstop485 (s : State) := decide (s ∈ [qstate484])
private theorem qsaved485 (s : State) (h : qstop485 s=true) : QuickCertified s := by
  simp only [qstop485, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked484
theorem qchecked485 : QuickCertified qstate485 := quickReplay qstop485 qsaved485 44 qstate485 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked485
