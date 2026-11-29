import DayFastP129

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate390 : State := ⟨1048447,[73, 1663, 5503, 15607, 131071, 524287, 1048447],1,11834136165412509557517888135636274537566260390799605760,5919779795648485978681957358591519655204148307960467015⟩
private def qstop390 (s : State) := decide (s ∈ [qstate389])
private theorem qsaved390 (s : State) (h : qstop390 s=true) : QuickCertified s := by
  simp only [qstop390, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked389
theorem qchecked390 : QuickCertified qstate390 := quickReplay qstop390 qsaved390 44 qstate390 (by decide +kernel)

def qstate391 : State := ⟨524287,[73, 1663, 5503, 8191, 15607, 131071, 524287],1,11287289560772217179600598346924477453880650629120,5646236572424248415687161447923948139681021842745⟩
private def qstop391 (s : State) := decide (s ∈ [qstate390])
private theorem qsaved391 (s : State) (h : qstop391 s=true) : QuickCertified s := by
  simp only [qstop391, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked390
theorem qchecked391 : QuickCertified qstate391 := quickReplay qstop391 qsaved391 44 qstate391 (by decide +kernel)

def qstate392 : State := ⟨2096893,[73, 1663, 5503, 131071, 499423, 2096893],1,23638098070230251283136143797640716326328033331923509177221120,11824458784902341952516291295314725430567876684882424220130955⟩
theorem qchecked392 : QuickCertified qstate392 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate392 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked392
