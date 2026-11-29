import DayFastP272

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate819 : State := ⟨524287,[43, 127, 8191, 9887, 131071, 149503, 507901, 524287],0,1656057072002554206069193260406639352356875019499612405760,828409663786474148638196911719050803844115662595392705015⟩
theorem qchecked819 : QuickCertified qstate819 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate819 (by decide +kernel)

def qstate820 : State := ⟨253951,[43, 127, 8191, 9887, 131071, 149503, 253951],0,6219070198864236873361390888422260311075061760,3110978425666306942158173662577574806286222845⟩
private def qstop820 (s : State) := decide (s ∈ [qstate818,qstate819])
private theorem qsaved820 (s : State) (h : qstop820 s=true) : QuickCertified s := by
  simp only [qstop820, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked818
  · subst s; exact qchecked819
theorem qchecked820 : QuickCertified qstate820 := quickReplay qstop820 qsaved820 44 qstate820 (by decide +kernel)

def qstate821 : State := ⟨262111,[31, 43, 127, 9887, 131071, 149503, 262111],0,6418901713570686016847675499882400983872962560,3210940953687212804501738748309204177382598045⟩
theorem qchecked821 : QuickCertified qstate821 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate821 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked821
