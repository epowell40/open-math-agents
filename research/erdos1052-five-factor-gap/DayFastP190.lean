import DayFastP189

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate570 : State := ⟨1048573,[103, 9343, 131071, 507901, 699007, 1048447, 1048573],1,8044054158166724946429491625333026610761755112633285384130709180907520,4023868139832826722554068702447506213819842370059415148823992215762565⟩
private def qstop570 (s : State) := decide (s ∈ [qstate567,qstate569])
private theorem qsaved570 (s : State) (h : qstop570 s=true) : QuickCertified s := by
  simp only [qstop570, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked567
  · subst s; exact qchecked569
theorem qchecked570 : QuickCertified qstate570 := quickReplay qstop570 qsaved570 44 qstate570 (by decide +kernel)

def qstate571 : State := ⟨1048447,[103, 9343, 131071, 507901, 524287, 699007, 1048447],1,7671422482501687955670741049590230742667427489746346356223508480,3837470676655632676555727357511118647743020629044821055686148905⟩
private def qstop571 (s : State) := decide (s ∈ [qstate570])
private theorem qsaved571 (s : State) (h : qstop571 s=true) : QuickCertified s := by
  simp only [qstop571, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked570
theorem qchecked571 : QuickCertified qstate571 := quickReplay qstop571 qsaved571 44 qstate571 (by decide +kernel)

def qstate572 : State := ⟨896927,[103, 8191, 131071, 507901, 524287, 699007, 896927],0,6562760980406538020678036896562220042919830457517407582059233280,3282885125905941501749825095203071891439628578027581952176324105⟩
theorem qchecked572 : QuickCertified qstate572 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate572 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked572
