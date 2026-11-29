import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate894 : State := ⟨131071,[31, 43, 73, 16381, 26161, 131071],1,7099870286562472166119360279144782888960,3551627266329714623113793287262889878695⟩
theorem qchecked894 : QuickCertified qstate894 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate894 (by decide +kernel)

def qstate895 : State := ⟨4194271,[43, 73, 16381, 26161, 63487, 524287, 786431, 4194271],0,779524457925133869988420460410351856424992337439695343410216960,389940539595306983786271432881378707814022869873619106111320455⟩
theorem qchecked895 : QuickCertified qstate895 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate895 (by decide +kernel)

def qstate896 : State := ⟨4194271,[43, 73, 16381, 26161, 63487, 1048573, 4194271],1,1039363961466966403438870742612615315118128350879022096024862720,519919893067630637538095516568810125476581420025393717888111765⟩
theorem qchecked896 : QuickCertified qstate896 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate896 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked896
