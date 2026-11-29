import DayFastP156

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate471 : State := ⟨566911,[127, 8191, 9343, 131071, 253951, 524287, 566911],1,11683758890512643328334880580224382550069637095096320,5844574240751643447799657731163109512255795831943395⟩
private def qstop471 (s : State) := decide (s ∈ [qstate468,qstate469,qstate470])
private theorem qsaved471 (s : State) (h : qstop471 s=true) : QuickCertified s := by
  simp only [qstop471, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked468
  · subst s; exact qchecked469
  · subst s; exact qchecked470
theorem qchecked471 : QuickCertified qstate471 := quickReplay qstop471 qsaved471 44 qstate471 (by decide +kernel)

def qstate472 : State := ⟨786431,[103, 8191, 9343, 131071, 253951, 524287, 699007, 786431],0,11329487356471089009559322467643803353759983831808642908160,5667351445686913007490125228691386589347871945385158433565⟩
theorem qchecked472 : QuickCertified qstate472 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate472 (by decide +kernel)

def qstate473 : State := ⟨1048447,[103, 131071, 253951, 524287, 699007, 896927, 1048447],0,13547325319422396396753402089629232567619758149255586598585630720,6776775516489840834503375405030458918892075943436386648211778435⟩
theorem qchecked473 : QuickCertified qstate473 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate473 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked473
