import DayFastP023

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate72 : State := ⟨131071,[43, 61, 607, 6007, 52321, 131071],0,8047237888782177099782462063121757444893573120,4025459392422454046339719959504089614568743685⟩
private def qstop72 (s : State) := decide (s ∈ [qstate71])
private theorem qsaved72 (s : State) (h : qstop72 s=true) : QuickCertified s := by
  simp only [qstop72, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked71
theorem qchecked72 : QuickCertified qstate72 := quickReplay qstop72 qsaved72 44 qstate72 (by decide +kernel)

def qstate73 : State := ⟨26161,[43, 61, 607, 6007, 26161],0,1173417544060673095209458767421767680,586992836311993852742487157287651035⟩
private def qstop73 (s : State) := decide (s ∈ [qstate72])
private theorem qsaved73 (s : State) (h : qstop73 s=true) : QuickCertified s := by
  simp only [qstop73, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked72
theorem qchecked73 : QuickCertified qstate73 := quickReplay qstop73 qsaved73 44 qstate73 (by decide +kernel)

def qstate74 : State := ⟨524287,[43, 61, 103, 127, 6007, 19423, 131071, 524287],0,59868744285311336566219391780689279489891368960,29948182612520735246981200270002690270392060885⟩
theorem qchecked74 : QuickCertified qstate74 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate74 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked74
