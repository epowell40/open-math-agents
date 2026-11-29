import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate780 : State := ⟨507901,[43, 127, 8191, 13183, 28031, 131071, 507901],0,789669548035885909113499288752860714128911504506880,395015801807449743089838013319504234548581205052585⟩
theorem qchecked780 : QuickCertified qstate780 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate780 (by decide +kernel)

def qstate781 : State := ⟨1048447,[13183, 28031, 131071, 338581, 524287, 1048447],0,1139447997390751013512842925100857079848855357090651176960,569985263884424124731494665729699390925071572828725082015⟩
theorem qchecked781 : QuickCertified qstate781 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate781 (by decide +kernel)

def qstate782 : State := ⟨1793983,[31, 43, 127, 13183, 131071, 262111, 524287, 1793983],0,1509347422597073283743542186341961465417217194752611450880,755019439792640551741329054115125523628026426420785701885⟩
theorem qchecked782 : QuickCertified qstate782 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate782 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked782
