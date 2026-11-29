import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate486 : State := ⟨67108351,[127, 9343, 262111, 566911, 8126431, 16777183, 67108351],1,28019800415340635714718065445750822955891797454789845031757596779521649766563840,14016306578580457561407067375599185302883719005591579828270980697940774035730435⟩
theorem qchecked486 : QuickCertified qstate486 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate486 (by decide +kernel)

def qstate487 : State := ⟨67108351,[127, 9343, 262111, 566911, 16777183, 65011447, 67108351],1,1821607797672296141054336346387026447554165883858602361210167351636839198673177222840320,911220372269134751989164806114195528561603845294909695651907963282199640362865281289445⟩
theorem qchecked487 : QuickCertified qstate487 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate487 (by decide +kernel)

def qstate488 : State := ⟨16777183,[127, 9343, 131071, 262111, 566911, 8126431, 16777183],1,417530748115236620841442588930671743449932989783296198836138857642065920,208860840263836278161671225919396906398187596735785980321152291433010685⟩
private def qstop488 (s : State) := decide (s ∈ [qstate486,qstate487])
private theorem qsaved488 (s : State) (h : qstop488 s=true) : QuickCertified s := by
  simp only [qstop488, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked486
  · subst s; exact qchecked487
theorem qchecked488 : QuickCertified qstate488 := quickReplay qstop488 qsaved488 44 qstate488 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked488
