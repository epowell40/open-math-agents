import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate141 : State := ⟨131071,[11, 6007, 7933, 8191, 9343, 52321, 131071],0,32877655767731741142997388707813458474141708026909357506560,16446594396068315755994745224906106686289985647227237829155⟩
theorem qchecked141 : QuickCertified qstate141 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate141 (by decide +kernel)

def qstate142 : State := ⟨26161,[11, 6007, 7933, 8191, 9343, 26161],0,4794094398429963802863516334246062922437324963840,2398243815449706680715475199130507413721324862205⟩
private def qstop142 (s : State) := decide (s ∈ [qstate141])
private theorem qsaved142 (s : State) (h : qstop142 s=true) : QuickCertified s := by
  simp only [qstop142, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked141
theorem qchecked142 : QuickCertified qstate142 := quickReplay qstop142 qsaved142 44 qstate142 (by decide +kernel)

def qstate143 : State := ⟨131071,[11, 103, 127, 6007, 7933, 9343, 16381, 131071],0,393470781458403872618689666307942738872964920670945280,196827608429467455744258205503886328139756811933087655⟩
theorem qchecked143 : QuickCertified qstate143 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate143 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked143
