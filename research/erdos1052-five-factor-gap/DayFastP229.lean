import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate687 : State := ⟨524287,[43, 127, 8191, 9343, 210943, 253951, 524287],1,33168374393942596657927418071585388325733662720,16591914500320442227435914531665349566759670685⟩
theorem qchecked687 : QuickCertified qstate687 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate687 (by decide +kernel)

def qstate688 : State := ⟨524287,[43, 127, 9343, 210943, 507901, 524221, 524287],1,2314761536237257309757718723653086006456025393047910985404252160,1157911136523711590017347796283801209606289554979222258945790235⟩
theorem qchecked688 : QuickCertified qstate688 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate688 (by decide +kernel)

def qstate689 : State := ⟨507901,[43, 127, 9343, 210943, 262111, 507901],1,8422113630158777970766500877831617329986867361218560,4213002599344702218722372034421520631564823412255305⟩
private def qstop689 (s : State) := decide (s ∈ [qstate688])
private theorem qsaved689 (s : State) (h : qstop689 s=true) : QuickCertified s := by
  simp only [qstop689, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked688
theorem qchecked689 : QuickCertified qstate689 := quickReplay qstop689 qsaved689 44 qstate689 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked689
