import DayFastP195

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate588 : State := ⟨67108351,[43, 127, 9343, 210943, 524287, 1048447, 12189647, 67108351],0,3728625345314902180735919330587328716668870133057760929683985455088926720,1865165148065681047675103253864881366480905960932398095979070514563309965⟩
private def qstop588 (s : State) := decide (s ∈ [qstate587])
private theorem qsaved588 (s : State) (h : qstop588 s=true) : QuickCertified s := by
  simp only [qstop588, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked587
theorem qchecked588 : QuickCertified qstate588 := quickReplay qstop588 qsaved588 44 qstate588 (by decide +kernel)

def qstate589 : State := ⟨306151423,[43, 127, 210943, 1048447, 16777183, 32505727, 67108351, 306151423],1,51070820002841761155728035689625654754936040071164943938749996513448883288485430789406720,25547086023899855601108079720388204902129794409355072491107752388519478084674094157889085⟩
theorem qchecked589 : QuickCertified qstate589 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate589 (by decide +kernel)

def qstate590 : State := ⟨67108351,[43, 127, 9343, 210943, 1048447, 16777183, 32505727, 67108351],1,166815555961097738208554064049121178528100003451772100654184762222268426517217280,83445916316710556661721215388204172750586216969355953282986218190857398316499395⟩
private def qstop590 (s : State) := decide (s ∈ [qstate589])
private theorem qsaved590 (s : State) (h : qstop590 s=true) : QuickCertified s := by
  simp only [qstop590, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked589
theorem qchecked590 : QuickCertified qstate590 := quickReplay qstop590 qsaved590 44 qstate590 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked590
