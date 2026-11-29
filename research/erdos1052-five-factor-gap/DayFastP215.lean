import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate645 : State := ⟨524287,[43, 127, 9343, 131071, 262111, 408703, 524287],1,8693828949145081895202671405579389304834701802864640,4348917222587958631135708456372731193155346408090435⟩
theorem qchecked645 : QuickCertified qstate645 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate645 (by decide +kernel)

def qstate646 : State := ⟨786431,[43, 127, 9343, 131071, 408703, 524221, 524287, 786431],0,3584161008356215846024198076164188631328927552766980110480834560,1792900467078966381250795274296608462844977690919012171166274185⟩
theorem qchecked646 : QuickCertified qstate646 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate646 (by decide +kernel)

def qstate647 : State := ⟨1048573,[43, 127, 9343, 131071, 408703, 524221, 1048573],1,4778872229482155703899354901015965690494663085575209811359825920,2390530156449062937863957744741773436844105576077267235595155355⟩
theorem qchecked647 : QuickCertified qstate647 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate647 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked647
