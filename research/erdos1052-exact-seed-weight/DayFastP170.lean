import DayFastP169

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate510 : State := ⟨8126431,[103, 9343, 262111, 1048573, 2097023, 4194271, 8126431],0,404867413464987189294128600380425650265275137677295621856024134291480148705280,202526308841499284004751113022079072229809590875614993696942215718692383677705⟩
theorem qchecked510 : QuickCertified qstate510 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate510 (by decide +kernel)

def qstate511 : State := ⟨4194271,[43, 103, 127, 9343, 253951, 262111, 1048573, 4194271],1,23757980230128789110882185078137212762238462039571488333323304960,11884431218979202302655608747944398612655865082804218346224167785⟩
theorem qchecked511 : QuickCertified qstate511 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate511 (by decide +kernel)

def qstate512 : State := ⟨1048573,[43, 103, 127, 9343, 131071, 253951, 262111, 1048573],1,5664387104634317734014910115065787999023063368224923975680,2833491498040828144546599098614371511200841596264098897335⟩
private def qstop512 (s : State) := decide (s ∈ [qstate509,qstate510,qstate511])
private theorem qsaved512 (s : State) (h : qstop512 s=true) : QuickCertified s := by
  simp only [qstop512, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked509
  · subst s; exact qchecked510
  · subst s; exact qchecked511
theorem qchecked512 : QuickCertified qstate512 := quickReplay qstop512 qsaved512 44 qstate512 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked512
