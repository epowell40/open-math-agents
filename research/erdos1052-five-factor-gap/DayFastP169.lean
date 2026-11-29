import DayFastP168

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate507 : State := ⟨33554167,[103, 127, 262111, 803497, 3145721, 8126431, 33554167],0,15615717788004213546325420602165476270239617015799645849129075658497082524749256458240,7811429289958309858651228000110330236108439583789283305712479686735386861144281627205⟩
theorem qchecked507 : QuickCertified qstate507 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate507 (by decide +kernel)

def qstate508 : State := ⟨803497,[103, 127, 131071, 253951, 262111, 524287, 803497],1,4340488806511953405906986295325967004368822200666800783360,2171238357464202579752443307179711537618594623429570160315⟩
private def qstop508 (s : State) := decide (s ∈ [qstate506,qstate507])
private theorem qsaved508 (s : State) (h : qstop508 s=true) : QuickCertified s := by
  simp only [qstop508, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked506
  · subst s; exact qchecked507
theorem qchecked508 : QuickCertified qstate508 := quickReplay qstop508 qsaved508 44 qstate508 (by decide +kernel)

def qstate509 : State := ⟨7698631,[253951, 262111, 1048573, 2097023, 4194271, 7698631],0,383553966249736816242335609896687388112403532537629521526875114814064327393280,191864709066346650124363458693771180721235587973653715209060896122862848948705⟩
theorem qchecked509 : QuickCertified qstate509 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate509 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked509
