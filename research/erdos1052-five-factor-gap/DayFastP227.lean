import DayFastP226

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate681 : State := ⟨63487,[43, 103, 127, 8191, 9343, 63487],1,74976834554312453799472837102141440,37505691049135045257805188401542045⟩
private def qstop681 (s : State) := decide (s ∈ [qstate680])
private theorem qsaved681 (s : State) (h : qstop681 s=true) : QuickCertified s := by
  simp only [qstop681, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked680
theorem qchecked681 : QuickCertified qstate681 := quickReplay qstop681 qsaved681 44 qstate681 (by decide +kernel)

def qstate682 : State := ⟨507901,[43, 103, 127, 9343, 262111, 507901],1,39925826902679279670275053463628343683569418240,19972232306095496028417022771182360313282846135⟩
theorem qchecked682 : QuickCertified qstate682 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate682 (by decide +kernel)

def qstate683 : State := ⟨262111,[43, 103, 127, 9343, 253951, 262111],1,78609312234799783561149697114065988485120,39323081281776361984751010081063751229635⟩
private def qstop683 (s : State) := decide (s ∈ [qstate682])
private theorem qsaved683 (s : State) (h : qstop683 s=true) : QuickCertified s := by
  simp only [qstop683, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked682
theorem qchecked683 : QuickCertified qstate683 := quickReplay qstop683 qsaved683 44 qstate683 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked683
