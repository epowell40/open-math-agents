import DayFastP052

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate159 : State := ⟨524287,[37, 43, 127, 751, 1663, 8191, 63463, 131071, 524287],0,135431943496169928343618795205624664043925370505789440,67747290677238582915009782715122870318251024922720705⟩
private def qstop159 (s : State) := decide (s ∈ [qstate157,qstate158])
private theorem qsaved159 (s : State) (h : qstop159 s=true) : QuickCertified s := by
  simp only [qstop159, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked157
  · subst s; exact qchecked158
theorem qchecked159 : QuickCertified qstate159 := quickReplay qstop159 qsaved159 44 qstate159 (by decide +kernel)

def qstate160 : State := ⟨1048447,[37, 43, 1663, 63463, 131071, 190753, 1048447],0,51662062725276819386162031562601240041211229142493649960960,25842867490766468765335520699750285838563119664231954484065⟩
theorem qchecked160 : QuickCertified qstate160 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate160 (by decide +kernel)

def qstate161 : State := ⟨4194271,[37, 43, 127, 751, 63463, 262111, 524287, 3405823, 4194271],0,507092056843789966726910552439448145208432075824169139701152663564451840,253662191830132014547334312219926654164602833637722388116911041144572415⟩
theorem qchecked161 : QuickCertified qstate161 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate161 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked161
