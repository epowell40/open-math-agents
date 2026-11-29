import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate660 : State := ⟨8126431,[43, 103, 127, 9343, 196583, 524287, 4194271, 8126431],0,138092979702066298576870495345748187191745429661491946977188904960,69078085732606490579133421254811846757115067620345417646357091435⟩
theorem qchecked660 : QuickCertified qstate660 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate660 (by decide +kernel)

def qstate661 : State := ⟨4194271,[43, 103, 127, 9343, 196583, 253951, 524287, 4194271],0,16993064078068492860934601476484167613996576807815772897280,8500421123689660390783287430215287222289227290596009200885⟩
private def qstop661 (s : State) := decide (s ∈ [qstate660])
private theorem qsaved661 (s : State) (h : qstop661 s=true) : QuickCertified s := by
  simp only [qstop661, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked660
theorem qchecked661 : QuickCertified qstate661 := quickReplay qstop661 qsaved661 44 qstate661 (by decide +kernel)

def qstate662 : State := ⟨306151423,[43, 103, 127, 524287, 3145327, 8126431, 33554167, 306151423],0,4461904803895283716022776798180116557110905989905739460102545845769122731190611251036160,2231972509057194753601618700832051828139165995773845714954869404278793152787865225596045⟩
theorem qchecked662 : QuickCertified qstate662 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate662 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked662
