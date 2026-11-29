import DayFastP149

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate450 : State := ⟨262111,[103, 127, 85303, 131071, 149503, 262111],1,590529775918543895934389231191216657437882549534720,295400685939728055700910007224291972141909996550115⟩
theorem qchecked450 : QuickCertified qstate450 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate450 (by decide +kernel)

def qstate451 : State := ⟨149503,[103, 127, 8191, 85303, 131071, 149503],1,2252967341894090678543482294558115070801346560,1127006062087161758571406797976017687704483965⟩
private def qstop451 (s : State) := decide (s ∈ [qstate449,qstate450])
private theorem qsaved451 (s : State) (h : qstop451 s=true) : QuickCertified s := by
  simp only [qstop451, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked449
  · subst s; exact qchecked450
theorem qchecked451 : QuickCertified qstate451 := quickReplay qstop451 qsaved451 44 qstate451 (by decide +kernel)

def qstate452 : State := ⟨524287,[73, 127, 85303, 131071, 210943, 524221, 524287],1,229003081269341758323176001381229204174302365835757360376709120,114553988244778485881840400531015288946194499624391126664294505⟩
theorem qchecked452 : QuickCertified qstate452 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate452 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked452
