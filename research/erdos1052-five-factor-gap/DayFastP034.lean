import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate102 : State := ⟨262111,[19, 43, 823, 1951, 131071, 190753, 262111],0,1060267832187321538766971961179612299860582030376960,530382767315993056232444842250781123200833989613685⟩
theorem qchecked102 : QuickCertified qstate102 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate102 (by decide +kernel)

def qstate103 : State := ⟨262111,[19, 43, 127, 751, 823, 131071, 249727, 262111],0,1388062977428915950560399120969742288075654661406720,694358135041236562223187856132070360904282866975915⟩
theorem qchecked103 : QuickCertified qstate103 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate103 (by decide +kernel)

def qstate104 : State := ⟨262111,[19, 43, 127, 751, 823, 1951, 131071, 262111],0,5558299339396927659535170749654593349867274240,2780468812107767931473920946201533518219026645⟩
theorem qchecked104 : QuickCertified qstate104 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate104 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked104
