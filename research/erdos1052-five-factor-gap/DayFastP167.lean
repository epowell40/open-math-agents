import DayFastP164
import DayFastP166

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate501 : State := ⟨8126431,[103, 9343, 131071, 262111, 699007, 3145721, 8126431],0,96528649898000699357153899503996319329141061351599424609568510170890240,48286399340548988814594083585612633940471399707265815329322215443045515⟩
theorem qchecked501 : QuickCertified qstate501 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate501 (by decide +kernel)

def qstate502 : State := ⟨699007,[103, 9343, 131071, 253951, 262111, 524287, 699007],1,3776034787469673261608903415220963267848633934177433026560,1888881738868943944613378940832098468041773612022986456765⟩
private def qstop502 (s : State) := decide (s ∈ [qstate492,qstate500,qstate501])
private theorem qsaved502 (s : State) (h : qstop502 s=true) : QuickCertified s := by
  simp only [qstop502, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked492
  · subst s; exact qchecked500
  · subst s; exact qchecked501
theorem qchecked502 : QuickCertified qstate502 := quickReplay qstop502 qsaved502 44 qstate502 (by decide +kernel)

def qstate503 : State := ⟨11184127,[103, 262111, 524287, 3587707, 4194271, 8126431, 11184127],0,6626544778789747935848503233117745979009882816801134323915724171214006159528857436160,3314787852289767947688026037878688472913272453010214744988932094205165367666024303185⟩
theorem qchecked503 : QuickCertified qstate503 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate503 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked503
