import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate888 : State := ⟨393143,[43, 103, 18541, 253951, 393143],0,3832916982473869156017879724922821865310781440,1917344077805539662362110872332699180528043485⟩
theorem qchecked888 : QuickCertified qstate888 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate888 (by decide +kernel)

def qstate889 : State := ⟨524287,[43, 103, 16381, 18541, 507901, 524287],1,2596136968519817481279965076418969419680417851637760,1298666585027591556761243720698217014626164853144865⟩
theorem qchecked889 : QuickCertified qstate889 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate889 (by decide +kernel)

def qstate890 : State := ⟨2373247,[43, 16381, 210943, 253951, 524287, 2373247],1,2558927485419321044275874597177203381477425772264748482560,1280049183806682386073601214006854244446660261924801282165⟩
theorem qchecked890 : QuickCertified qstate890 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate890 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked890
