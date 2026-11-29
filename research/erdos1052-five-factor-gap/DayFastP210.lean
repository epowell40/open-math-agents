import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate630 : State := ⟨524287,[31, 43, 103, 8191, 9343, 131071, 195071, 524287],0,15831068768045260666044906088661488195558440960,7919190290530520659970709906018048986869266845⟩
theorem qchecked630 : QuickCertified qstate630 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate630 (by decide +kernel)

def qstate631 : State := ⟨8126431,[43, 9343, 195071, 524287, 4194271, 6749383, 8126431],0,924873864951157376862229990204278802767473646285811793105207329680261120,462648458219388373598876068536477743623435912378670573829012203242232885⟩
theorem qchecked631 : QuickCertified qstate631 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate631 (by decide +kernel)

def qstate632 : State := ⟨8126431,[43, 8191, 195071, 524287, 4194271, 7698631, 8126431],0,1054950130660317833234503088570208381669699215876979560857276532926709760,527716350153782669323683196877855677751497587490844276946177457592635445⟩
theorem qchecked632 : QuickCertified qstate632 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate632 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked632
