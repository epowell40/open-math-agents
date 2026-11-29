import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate705 : State := ⟨156971,[31, 43, 8191, 9343, 156971],0,185377767037228050935780780393103360,92732462231224930917556952267053985⟩
theorem qchecked705 : QuickCertified qstate705 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate705 (by decide +kernel)

def qstate706 : State := ⟨262111,[31, 43, 103, 127, 9343, 262111],1,309543977739099450136835689870786560,154845152339531492235710865801133885⟩
theorem qchecked706 : QuickCertified qstate706 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate706 (by decide +kernel)

def qstate707 : State := ⟨196583,[31, 43, 103, 127, 9343, 196583],0,232157983304324587602626767403089920,116133716564211800871282583072760405⟩
theorem qchecked707 : QuickCertified qstate707 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate707 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked707
