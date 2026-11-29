import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate924 : State := ⟨22368253,[31, 73, 6143, 13183, 131071, 524287, 22368253],0,21484494571917990228425780007087121932148274001944248320,10747160068889717538579397085129272882456410649922348585⟩
theorem qchecked924 : QuickCertified qstate924 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate924 (by decide +kernel)

def qstate925 : State := ⟨13393927,[31, 43, 73, 6143, 131071, 524287, 13393927],0,1150267599294814273872453429344119921064363950080,575396861458535621704376521785509732182109035445⟩
theorem qchecked925 : QuickCertified qstate925 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate925 (by decide +kernel)

def qstate926 : State := ⟨8126401,[43, 73, 127, 6143, 13183, 524287, 8126401],0,697893621605594513037971631109926439411746078720,349106399516251308130473390740018821449036048035⟩
theorem qchecked926 : QuickCertified qstate926 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate926 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked926
