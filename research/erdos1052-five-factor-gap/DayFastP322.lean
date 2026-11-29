import DayFastP321

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate966 : State := ⟨4943,[31, 43, 73, 127, 4943],0,76276567902554428161392640,38157481470619145013263885⟩
private def qstop966 (s : State) := decide (s ∈ [qstate965])
private theorem qsaved966 (s : State) (h : qstop966 s=true) : QuickCertified s := by
  simp only [qstop966, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked965
theorem qchecked966 : QuickCertified qstate966 := quickReplay qstop966 qsaved966 44 qstate966 (by decide +kernel)

def qstate967 : State := ⟨677077,[103, 9343, 131071, 524287, 677077],1,52815265617250922368141005939747657178027130880,26419795715851097283982846050406946293538792545⟩
theorem qchecked967 : QuickCertified qstate967 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate967 (by decide +kernel)

def qstate968 : State := ⟨524287,[43, 7873, 9343, 131071, 210943, 524287],1,16454623234494960060768680058950563739719434240,8231074113710520390406399116217199036443349155⟩
theorem qchecked968 : QuickCertified qstate968 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate968 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked968
