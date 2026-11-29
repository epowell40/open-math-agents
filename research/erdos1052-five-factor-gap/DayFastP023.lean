import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate69 : State := ⟨26161,[61, 607, 751, 5503, 26161],0,1074981718127487469379637326213283840,537742896325104406799052243474936515⟩
theorem qchecked69 : QuickCertified qstate69 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate69 (by decide +kernel)

def qstate70 : State := ⟨131071,[103, 127, 607, 6007, 20983, 131071],0,123361556306405072010481349436610675998720,61709588986140286412690013339267055537955⟩
theorem qchecked70 : QuickCertified qstate70 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate70 (by decide +kernel)

def qstate71 : State := ⟨7995391,[43, 607, 6007, 52321, 131071, 7995391],0,64340821438065908526183898919787194500842515375063040,32185121797039957280018179906739362567516402140355835⟩
theorem qchecked71 : QuickCertified qstate71 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate71 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked71
