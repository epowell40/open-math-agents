import DayFastP202

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate609 : State := ⟨699007,[8191, 9343, 131071, 210943, 253951, 699007],1,5796239762090256651166132162845689780698609027645440,2899449503871652888696776804539558435504783551659235⟩
private def qstop609 (s : State) := decide (s ∈ [qstate608])
private theorem qsaved609 (s : State) (h : qstop609 s=true) : QuickCertified s := by
  simp only [qstop609, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked608
theorem qchecked609 : QuickCertified qstate609 := quickReplay qstop609 qsaved609 44 qstate609 (by decide +kernel)

def qstate610 : State := ⟨1048447,[43, 127, 9343, 131071, 210943, 253951, 1048447],1,8693828949145081895202671405579389304834701802864640,4348910860671957299705824906458857240384837062270435⟩
theorem qchecked610 : QuickCertified qstate610 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate610 (by decide +kernel)

def qstate611 : State := ⟨4194271,[43, 127, 210943, 253951, 896927, 2096893, 4194271],0,68580672788111341232927910722451151586288339474660825008138483201474560,34306021960644098239288082399658216750852416716322503528891700290859735⟩
theorem qchecked611 : QuickCertified qstate611 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate611 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked611
