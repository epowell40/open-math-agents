import DayFastP177

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate534 : State := ⟨54001663,[43, 127, 9343, 131071, 507901, 524221, 54001663],1,148144738319184467824493998313797504413185625155066303065872138240,74106238632336062786068457202716338353203186158148864387593500955⟩
private def qstop534 (s : State) := decide (s ∈ [qstate533])
private theorem qsaved534 (s : State) (h : qstop534 s=true) : QuickCertified s := by
  simp only [qstop534, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked533
theorem qchecked534 : QuickCertified qstate534 := quickReplay qstop534 qsaved534 44 qstate534 (by decide +kernel)

def qstate535 : State := ⟨1714552831,[43, 507901, 524221, 67108351, 306151423, 1714552831],1,96636861867361121924460122480811445668097156984995820221225917523460930739644661760,48340524447956663921549298944351699455306008432920668227779793898647517020537564955⟩
theorem qchecked535 : QuickCertified qstate535 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate535 (by decide +kernel)

def qstate536 : State := ⟨306151423,[43, 103, 127, 507901, 524221, 67108351, 306151423],1,56362720392019463839105613795872488849674103821955496452865161709674823680,28194246087921605678156731552095112696650412187223333351913373556844056805⟩
private def qstop536 (s : State) := decide (s ∈ [qstate535])
private theorem qsaved536 (s : State) (h : qstop536 s=true) : QuickCertified s := by
  simp only [qstop536, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked535
theorem qchecked536 : QuickCertified qstate536 := quickReplay qstop536 qsaved536 44 qstate536 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked536
