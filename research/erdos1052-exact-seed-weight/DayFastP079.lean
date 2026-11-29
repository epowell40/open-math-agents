import DayFastP078

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate237 : State := ⟨524287,[751, 1117, 8191, 9397, 253951, 524287],0,829269024061901041099552028173770348067553280,414825212312885288315641925011215288802557155⟩
private def qstop237 (s : State) := decide (s ∈ [qstate236])
private theorem qsaved237 (s : State) (h : qstop237 s=true) : QuickCertified s := by
  simp only [qstop237, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked236
theorem qchecked237 : QuickCertified qstate237 := quickReplay qstop237 qsaved237 44 qstate237 (by decide +kernel)

def qstate238 : State := ⟨9397,[31, 751, 1117, 8191, 9397],0,6228362601114474846076821338849280,3115631797824565647979501596761315⟩
private def qstop238 (s : State) := decide (s ∈ [qstate237])
private theorem qsaved238 (s : State) (h : qstop238 s=true) : QuickCertified s := by
  simp only [qstop238, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked237
theorem qchecked238 : QuickCertified qstate238 := quickReplay qstop238 qsaved238 44 qstate238 (by decide +kernel)

def qstate239 : State := ⟨6152191,[16381, 37591, 63487, 131071, 524287, 571903, 6152191],0,6265061030119528621833071705094720454474535702402995132773338972160,3133963127082445769869921406510588005136932050406493233687938541715⟩
theorem qchecked239 : QuickCertified qstate239 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate239 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked239
