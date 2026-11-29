import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate378 : State := ⟨131071,[43, 73, 1663, 6143, 8191, 15607, 131071],0,24032144720257888821483377884814901919088640,12021841118373878623543810939282229713860935⟩
theorem qchecked378 : QuickCertified qstate378 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate378 (by decide +kernel)

def qstate379 : State := ⟨100447,[1663, 6143, 8191, 15607, 100447],0,18417212469943728762362383588973138946293760,9213005735954566502880920855247019768432295⟩
theorem qchecked379 : QuickCertified qstate379 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate379 (by decide +kernel)

def qstate380 : State := ⟨524287,[1663, 1951, 8191, 24571, 25111, 131071, 524287],0,498123465874875141754053942922871052295556502713794560,249176730383523536442002766073686447494608502728197635⟩
theorem qchecked380 : QuickCertified qstate380 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate380 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked380
