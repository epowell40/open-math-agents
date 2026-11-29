import DayFastP262

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate789 : State := ⟨253951,[43, 127, 8191, 13183, 28031, 253951],0,11861935041168664690706998612255592939520,5933743763427048969381821668654272081635⟩
private def qstop789 (s : State) := decide (s ∈ [qstate788])
private theorem qsaved789 (s : State) (h : qstop789 s=true) : QuickCertified s := by
  simp only [qstop789, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked788
theorem qchecked789 : QuickCertified qstate789 := quickReplay qstop789 qsaved789 44 qstate789 (by decide +kernel)

def qstate790 : State := ⟨16777183,[31, 25111, 131071, 1048447, 13393927, 16777183],1,677461920947795755002379067917215512680505458191240216580152360960,338885846024236403080959238012242097552184695573615170257314638115⟩
theorem qchecked790 : QuickCertified qstate790 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate790 (by decide +kernel)

def qstate791 : State := ⟨13393927,[31, 25111, 131071, 524287, 1048447, 13393927],1,40379954165597501642848946993560749687224355302489393725440,20199210202585046791285476114329926397785891443969775513405⟩
private def qstop791 (s : State) := decide (s ∈ [qstate790])
private theorem qsaved791 (s : State) (h : qstop791 s=true) : QuickCertified s := by
  simp only [qstop791, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked790
theorem qchecked791 : QuickCertified qstate791 := quickReplay qstop791 qsaved791 44 qstate791 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked791
