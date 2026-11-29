import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate978 : State := ⟨131071,[11, 73, 127, 191, 823, 1951, 131071],0,879974068813347099418594960484597760,440197483727453467090268521775492045⟩
theorem qchecked978 : QuickCertified qstate978 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate978 (by decide +kernel)

def qstate979 : State := ⟨131071,[11, 191, 823, 1951, 74167, 131071],0,65265916735748327669678351029221646663680,32648126775614041293683945454522918501515⟩
theorem qchecked979 : QuickCertified qstate979 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate979 (by decide +kernel)

def qstate980 : State := ⟨33554167,[73, 127, 823, 1048573, 1075693, 3995647, 33554167],0,10581652604486050235936314933302012735365487656682554486663065206650521341768908144640,5293245563063732659287431066324926262622742651354903168478546171535044936304511546805⟩
theorem qchecked980 : QuickCertified qstate980 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate980 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked980
