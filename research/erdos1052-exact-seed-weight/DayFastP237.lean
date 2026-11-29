import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate711 : State := ⟨524287,[8191, 26161, 50221, 63487, 131071, 524287],1,18193672083231054345929093092652264510390346411650580480,9101023381059360414754513052427384746701614941338174705⟩
theorem qchecked711 : QuickCertified qstate711 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate711 (by decide +kernel)

def qstate712 : State := ⟨411410431,[31, 2096893, 67108351, 214306783, 411410431],1,2491381908861590948050760695878695920775137580714121530236411248995021226982480801288358461440,1246260546257795797621112316701147708298113687938450776394244766111469390872628952409291398995⟩
theorem qchecked712 : QuickCertified qstate712 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate712 (by decide +kernel)

def qstate713 : State := ⟨67108351,[31, 50221, 2096893, 6697087, 67108351],1,28257197537344782100999868307682781136068986179622899696566816658756080762880,14135059166669241013186668611225420469159964889119466117902665466718780035315⟩
private def qstop713 (s : State) := decide (s ∈ [qstate712])
private theorem qsaved713 (s : State) (h : qstop713 s=true) : QuickCertified s := by
  simp only [qstop713, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked712
theorem qchecked713 : QuickCertified qstate713 := quickReplay qstop713 qsaved713 44 qstate713 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked713
