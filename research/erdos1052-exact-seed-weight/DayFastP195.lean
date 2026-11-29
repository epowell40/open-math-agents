import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate585 : State := ⟨2147483647,[127, 131071, 210943, 524287, 1048447, 12855967, 32505727, 2147483647],1,4090492061170920646902397009306896159677537429713182076232220836129819491502653440,2046181214850881290972705101736942714328681639265245655799495862733810015571522435⟩
theorem qchecked585 : QuickCertified qstate585 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate585 (by decide +kernel)

def qstate586 : State := ⟨12855967,[127, 131071, 210943, 253951, 524287, 1048447, 12855967],1,58598404531254879952361172293199410161252917139037287964485877760,29312600177072489636713662630412089678651639347061474159962010115⟩
private def qstop586 (s : State) := decide (s ∈ [qstate585])
private theorem qsaved586 (s : State) (h : qstop586 s=true) : QuickCertified s := by
  simp only [qstop586, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked585
theorem qchecked586 : QuickCertified qstate586 := quickReplay qstop586 qsaved586 44 qstate586 (by decide +kernel)

def qstate587 : State := ⟨290257567,[127, 9343, 524287, 1048447, 67108351, 195034351, 290257567],0,211078214174048806108630860084972744048364108920890657403410252337303416724027443427409920,105587364982406389560724954105087130056336847292750572924425505263439391345351804522329405⟩
theorem qchecked587 : QuickCertified qstate587 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate587 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked587
