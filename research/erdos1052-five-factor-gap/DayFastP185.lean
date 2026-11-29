import DayFastP171
import DayFastP179
import DayFastP182
import DayFastP183
import DayFastP184

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate555 : State := ⟨524221,[43, 103, 127, 9343, 131071, 253951, 524221],1,5401310773687250077351020661378895133494028093358080,2701895626966920899661245441804552093840981987627785⟩
private def qstop555 (s : State) := decide (s ∈ [qstate548,qstate549,qstate550,qstate551,qstate553,qstate554])
private theorem qsaved555 (s : State) (h : qstop555 s=true) : QuickCertified s := by
  simp only [qstop555, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst s; exact qchecked548
  · subst s; exact qchecked549
  · subst s; exact qchecked550
  · subst s; exact qchecked551
  · subst s; exact qchecked553
  · subst s; exact qchecked554
theorem qchecked555 : QuickCertified qstate555 := quickReplay qstop555 qsaved555 44 qstate555 (by decide +kernel)

def qstate556 : State := ⟨262111,[43, 103, 127, 9343, 131071, 253951, 262111],1,10303479773239677230927013100134857242721648640,5154115586683709541703299642335106937419489085⟩
private def qstop556 (s : State) := decide (s ∈ [qstate513,qstate539,qstate555])
private theorem qsaved556 (s : State) (h : qstop556 s=true) : QuickCertified s := by
  simp only [qstop556, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked513
  · subst s; exact qchecked539
  · subst s; exact qchecked555
theorem qchecked556 : QuickCertified qstate556 := quickReplay qstop556 qsaved556 44 qstate556 (by decide +kernel)

def qstate557 : State := ⟨1048447,[43, 103, 127, 9343, 131071, 507901, 524287, 786431, 1048447],0,8630877079745535762615094856012154858624551272111619119691857920,4317418712134450529760642198854698950458566876040365357777981865⟩
theorem qchecked557 : QuickCertified qstate557 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate557 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked557
