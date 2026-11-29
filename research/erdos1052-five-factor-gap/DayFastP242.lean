import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate726 : State := ⟨149503,[31, 43, 127, 8191, 13183, 131071, 149503],1,32652208285367507105602060696101417123840,16334159419325659155258570439099942080355⟩
theorem qchecked726 : QuickCertified qstate726 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate726 (by decide +kernel)

def qstate727 : State := ⟨149503,[43, 127, 8191, 13183, 63487, 131071, 149503],1,2073023399621412291120463629474086770358353920,1037006779054728122789900861467138022855497885⟩
theorem qchecked727 : QuickCertified qstate727 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate727 (by decide +kernel)

def qstate728 : State := ⟨66047,[73, 127, 8191, 13183, 63487, 66047],0,6987167216030857283567136168862883512320,3495249408148245427699604416844234537315⟩
theorem qchecked728 : QuickCertified qstate728 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate728 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked728
