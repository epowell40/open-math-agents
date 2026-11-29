import DayFastP174

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate525 : State := ⟨536866807,[43, 103, 127, 9343, 262111, 507901, 524287, 536866807],1,98850049626476166295119207287534247505891803694604936121798208291854090240,49447624425667792591822782762787485704257053052453773472535958473913244015⟩
theorem qchecked525 : QuickCertified qstate525 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate525 (by decide +kernel)

def qstate526 : State := ⟨67108351,[43, 103, 127, 9343, 262111, 507901, 524287, 67108351],1,184123972936088398102493993794330916255660572881989262636251873280,92104082019858963997792440840522080748152964227594300633557251145⟩
private def qstop526 (s : State) := decide (s ∈ [qstate523,qstate524,qstate525])
private theorem qsaved526 (s : State) (h : qstop526 s=true) : QuickCertified s := by
  simp only [qstop526, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked523
  · subst s; exact qchecked524
  · subst s; exact qchecked525
theorem qchecked526 : QuickCertified qstate526 := quickReplay qstop526 qsaved526 44 qstate526 (by decide +kernel)

def qstate527 : State := ⟨100650623,[43, 103, 127, 9343, 131071, 507901, 524287, 100650623],0,276153298614402114779639297827661367449821747861871166880072335360,138139785853803844748209947749858897181930486547107678894044528585⟩
theorem qchecked527 : QuickCertified qstate527 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate527 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked527
