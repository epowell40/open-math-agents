import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate615 : State := ⟨2096893,[127, 131071, 210943, 253951, 803497, 2096893],1,14647798880477091102937034131834040161451134017866188872933703680,7327250438086162454387145050393996604465987614262979397850817135⟩
theorem qchecked615 : QuickCertified qstate615 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate615 (by decide +kernel)

def qstate616 : State := ⟨67108351,[43, 127, 9343, 210943, 507901, 1048447, 67108351],1,296324518944017265696201271262751318348953734481951469555217858560,148230011169474326718614471441366893510575689426503217454882614185⟩
theorem qchecked616 : QuickCertified qstate616 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate616 (by decide +kernel)

def qstate617 : State := ⟨1048447,[43, 127, 9343, 131071, 210943, 507901, 1048447],1,4415613110928685384737227212236582986704154715078556385280,2208816175046147784477888175815360051248699128764216206935⟩
private def qstop617 (s : State) := decide (s ∈ [qstate616])
private theorem qsaved617 (s : State) (h : qstop617 s=true) : QuickCertified s := by
  simp only [qstop617, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked616
theorem qchecked617 : QuickCertified qstate617 := quickReplay qstop617 qsaved617 44 qstate617 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked617
