import DayFastP167

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate504 : State := ⟨4194271,[43, 103, 127, 253951, 262111, 524287, 3587707, 4194271],0,72909664966543161536788105480126272356641291643537815245255366106152960,36471514365735760927835790002591668791447458229244410674213109126163505⟩
private def qstop504 (s : State) := decide (s ∈ [qstate503])
private theorem qsaved504 (s : State) (h : qstop504 s=true) : QuickCertified s := by
  simp only [qstop504, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked503
theorem qchecked504 : QuickCertified qstate504 := quickReplay qstop504 qsaved504 44 qstate504 (by decide +kernel)

def qstate505 : State := ⟨896927,[43, 103, 127, 131071, 253951, 262111, 524287, 896927],0,4845196807269157290314775399433637586272173619348986920960,2423708248126993414100637237200359342102874335322738075165⟩
private def qstop505 (s : State) := decide (s ∈ [qstate504])
private theorem qsaved505 (s : State) (h : qstop505 s=true) : QuickCertified s := by
  simp only [qstop505, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked504
theorem qchecked505 : QuickCertified qstate505 := quickReplay qstop505 qsaved505 44 qstate505 (by decide +kernel)

def qstate506 : State := ⟨4194271,[103, 127, 253951, 262111, 524287, 803497, 4194271],1,18205190667466503835700307222869434279348028629235143855224913920,9106762076799738418380860142447955890599080489806566665874555365⟩
theorem qchecked506 : QuickCertified qstate506 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate506 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked506
