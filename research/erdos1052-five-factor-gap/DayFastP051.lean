import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate153 : State := ⟨1015423,[43, 751, 1663, 8191, 37591, 524287, 1015423],0,621479201648928216100258514327373336271880191412797440,310882013505950073223585353768793214195254444181085905⟩
theorem qchecked153 : QuickCertified qstate153 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate153 (by decide +kernel)

def qstate154 : State := ⟨682237,[751, 1663, 8191, 37591, 524287, 682237],0,417556338607873645192361189313703960307669503605473280,208873752365525362440912999803195491999814664661694195⟩
theorem qchecked154 : QuickCertified qstate154 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate154 (by decide +kernel)

def qstate155 : State := ⟨1048447,[43, 751, 1663, 7933, 37591, 524287, 1048447],0,641691181231106897526436088598955628060376988259450880,320992644852709497835924923310610394922482488813358545⟩
theorem qchecked155 : QuickCertified qstate155 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate155 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked155
