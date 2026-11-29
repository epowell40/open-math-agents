import DayFastP214
import DayFastP215
import DayFastP216
import DayFastP217
import DayFastP218

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate657 : State := ⟨699007,[31, 103, 9343, 131071, 524221, 524287, 699007],1,7794703362670611204271447226774996086654748055704866652160,3899143827083243080709153032443044095181064869476009085815⟩
private def qstop657 (s : State) := decide (s ∈ [qstate656])
private theorem qsaved657 (s : State) (h : qstop657 s=true) : QuickCertified s := by
  simp only [qstop657, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked656
theorem qchecked657 : QuickCertified qstate657 := quickReplay qstop657 qsaved657 44 qstate657 (by decide +kernel)

def qstate658 : State := ⟨524287,[31, 43, 103, 127, 9343, 131071, 524221, 524287],1,11151093210193032417756945881556428662697348321771520,5578118426687061904543378009723856978801449584161545⟩
private def qstop658 (s : State) := decide (s ∈ [qstate655,qstate657])
private theorem qsaved658 (s : State) (h : qstop658 s=true) : QuickCertified s := by
  simp only [qstop658, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked655
  · subst s; exact qchecked657
theorem qchecked658 : QuickCertified qstate658 := quickReplay qstop658 qsaved658 44 qstate658 (by decide +kernel)

def qstate659 : State := ⟨262111,[31, 43, 103, 127, 9343, 131071, 262111],1,40572548250219243128335327542743735992320,20295708962294732218826858891420419440835⟩
private def qstop659 (s : State) := decide (s ∈ [qstate644,qstate645,qstate648,qstate649,qstate650,qstate651,qstate653,qstate658])
private theorem qsaved659 (s : State) (h : qstop659 s=true) : QuickCertified s := by
  simp only [qstop659, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h
  · subst s; exact qchecked644
  · subst s; exact qchecked645
  · subst s; exact qchecked648
  · subst s; exact qchecked649
  · subst s; exact qchecked650
  · subst s; exact qchecked651
  · subst s; exact qchecked653
  · subst s; exact qchecked658
theorem qchecked659 : QuickCertified qstate659 := quickReplay qstop659 qsaved659 44 qstate659 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked659
