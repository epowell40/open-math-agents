import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate594 : State := ⟨4194271,[43, 127, 8191, 9343, 210943, 253951, 524287, 4194271],1,18234367542038416951822063717573537282621647225348402708480,9121360102829176641993453149010358640021550552998957025085⟩
theorem qchecked594 : QuickCertified qstate594 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate594 (by decide +kernel)

def qstate595 : State := ⟨4194271,[43, 127, 8191, 9343, 253951, 524287, 1265657, 4194271],0,23078473154521258722409209520656688050048348783940008675209379840,11544513263666467221175507932217003485253755608257000951498005845⟩
theorem qchecked595 : QuickCertified qstate595 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate595 (by decide +kernel)

def qstate596 : State := ⟨8126431,[43, 127, 8191, 9343, 131071, 524287, 1265657, 8126431],0,44714706808247653362029290743034588787739684766503262682653655040,22367579602217012893693446155747722512368457460513054234998857045⟩
theorem qchecked596 : QuickCertified qstate596 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate596 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked596
