import DayFiveExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def state3 : State := ⟨131071,[43, 61, 127, 607, 751, 8191, 13183, 131071],0,105681453102807385085958243097119062753280,52866263863192651662082426211105774660915⟩
theorem checked3 : Certified state3 := replay (fun _ => false) (by intro s h; contradiction) 44 state3 (by decide +kernel)

def state4 : State := ⟨31231,[43, 127, 607, 751, 8191, 13183, 31231],0,25181908747153322227513487612985401671680,12596732204006757437255352083977725419315⟩
theorem checked4 : Certified state4 := replay (fun _ => false) (by intro s h; contradiction) 44 state4 (by decide +kernel)

def state5 : State := ⟨3348481,[751, 52201, 131071, 499711, 1048573, 2096893, 3348481],0,11156964235778967108147227465825540671130068671051511217354835102106183450503413760,5581034431155611135042876166885121258336033980173306095394564758618400239882501565⟩
theorem checked5 : Certified state5 := replay (fun _ => false) (by intro s h; contradiction) 44 state5 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.checked5
