import DayFastP161
import DayFastP163
import DayFastP167
import DayFastP168
import DayFastP169
import DayFastP170

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate513 : State := ⟨524287,[43, 103, 127, 9343, 131071, 253951, 262111, 524287],1,5401990803352283896048261844243504034072047722168320,2702235798595642024490997859580946210898851673907395⟩
private def qstop513 (s : State) := decide (s ∈ [qstate483,qstate485,qstate490,qstate491,qstate502,qstate505,qstate508,qstate512])
private theorem qsaved513 (s : State) (h : qstop513 s=true) : QuickCertified s := by
  simp only [qstop513, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h
  · subst s; exact qchecked483
  · subst s; exact qchecked485
  · subst s; exact qchecked490
  · subst s; exact qchecked491
  · subst s; exact qchecked502
  · subst s; exact qchecked505
  · subst s; exact qchecked508
  · subst s; exact qchecked512
theorem qchecked513 : QuickCertified qstate513 := quickReplay qstop513 qsaved513 44 qstate513 (by decide +kernel)

def qstate514 : State := ⟨2147483647,[43, 127, 9343, 131071, 262111, 507901, 524287, 54001663, 2147483647],1,318178456975851265879192994981544459326402914950720325084211537873291182080,159161971748205092148478724640748789796515166614105986016196762829839687095⟩
theorem qchecked514 : QuickCertified qstate514 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate514 (by decide +kernel)

def qstate515 : State := ⟨799014911,[43, 9343, 131071, 262111, 507901, 524287, 54001663, 799014911],0,118384757917772785449191924890594178714218272066625433454184175712621035520,59219444519931474063869100538124564006340148844132299816902261612878519735⟩
theorem qchecked515 : QuickCertified qstate515 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate515 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked515
