import DayFastP162

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate489 : State := ⟨16252861,[127, 9343, 131071, 262111, 524287, 566911, 16252861],1,404482041197956754594948131868431282245647707755683136383813008553410560,202333502898033260751758978999487287199511006208299883473192344179127895⟩
theorem qchecked489 : QuickCertified qstate489 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate489 (by decide +kernel)

def qstate490 : State := ⟨566911,[127, 9343, 131071, 253951, 262111, 524287, 566911],1,3062453410310049968076512218643773358963852718269886627840,1531927198817654015746216087572893797366878901306515206845⟩
private def qstop490 (s : State) := decide (s ∈ [qstate488,qstate489])
private theorem qsaved490 (s : State) (h : qstop490 s=true) : QuickCertified s := by
  simp only [qstop490, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked488
  · subst s; exact qchecked489
theorem qchecked490 : QuickCertified qstate490 := quickReplay qstop490 qsaved490 44 qstate490 (by decide +kernel)

def qstate491 : State := ⟨4194271,[43, 103, 9343, 253951, 262111, 524287, 780287, 4194271],0,17679311977797210876630584422510504238920214565622605069963755520,8843702043218378526943033039289864377848187010218702103449370915⟩
theorem qchecked491 : QuickCertified qstate491 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate491 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked491
