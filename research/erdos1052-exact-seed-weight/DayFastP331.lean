import DayFastP330

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate993 : State := ⟨1685503,[11, 73, 127, 487, 3061, 8191, 524287, 1685503],0,113994409427412103423605281045643161865824546051850240,57023268476818671602995805145956461919162091971183795⟩
private def qstop993 (s : State) := decide (s ∈ [qstate992])
private theorem qsaved993 (s : State) (h : qstop993 s=true) : QuickCertified s := by
  simp only [qstop993, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked992
theorem qchecked993 : QuickCertified qstate993 := quickReplay qstop993 qsaved993 44 qstate993 (by decide +kernel)

def qstate994 : State := ⟨131071,[11, 127, 487, 823, 3061, 9343, 131071],0,19285755663163945393714546760596048941919764480,9647383068227502954455692369884248599637063885⟩
theorem qchecked994 : QuickCertified qstate994 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate994 (by decide +kernel)

def qstate995 : State := ⟨3061,[11, 73, 127, 487, 823, 3061],0,15746857746957055014873650597053071360,7878010615165945177737837318125876045⟩
private def qstop995 (s : State) := decide (s ∈ [qstate993,qstate994])
private theorem qsaved995 (s : State) (h : qstop995 s=true) : QuickCertified s := by
  simp only [qstop995, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked993
  · subst s; exact qchecked994
theorem qchecked995 : QuickCertified qstate995 := quickReplay qstop995 qsaved995 44 qstate995 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked995
