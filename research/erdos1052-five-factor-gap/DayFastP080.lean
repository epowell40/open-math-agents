import DayFastP079

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate240 : State := ⟨63487,[751, 1117, 16381, 37591, 63487],0,25911493591655851088128779078565036472401920,12961820280801318886442070532608327477728915⟩
private def qstop240 (s : State) := decide (s ∈ [qstate239])
private theorem qsaved240 (s : State) (h : qstop240 s=true) : QuickCertified s := by
  simp only [qstop240, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked239
theorem qchecked240 : QuickCertified qstate240 := quickReplay qstop240 qsaved240 44 qstate240 (by decide +kernel)

def qstate241 : State := ⟨524287,[31, 751, 1117, 16381, 75181, 131071, 524287],0,2108601542010532850759489858429835789659770015375687680,1054787538363243221640165547007669428844329914844362665⟩
theorem qchecked241 : QuickCertified qstate241 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate241 (by decide +kernel)

def qstate242 : State := ⟨16777183,[1117, 16381, 131071, 6152191, 8126431, 9623167, 16777183],0,4322281806300667129067386223337811732602716080995841637201812964200574099170143586222080,2162129210103655016882888238724835291323881988456582444441556577334024668969519974462615⟩
theorem qchecked242 : QuickCertified qstate242 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate242 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked242
