import DayFastP014

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate45 : State := ⟨6152191,[43, 61, 607, 16381, 26161, 131071, 524287, 6152191],0,11081262502646244997690865013587719235060240576318149754880,5543167698877898830719877809739777272870589446136611862985⟩
private def qstop45 (s : State) := decide (s ∈ [qstate44])
private theorem qsaved45 (s : State) (h : qstop45 s=true) : QuickCertified s := by
  simp only [qstop45, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked44
theorem qchecked45 : QuickCertified qstate45 := quickReplay qstop45 qsaved45 44 qstate45 (by decide +kernel)

def qstate46 : State := ⟨7995391,[43, 607, 751, 16381, 26161, 524287, 4194271, 7995391],0,60402611374901589331264904324229156010012244092962339177218703360,30215125482249818900885134876467689832813686225376743723513670935⟩
theorem qchecked46 : QuickCertified qstate46 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate46 (by decide +kernel)

def qstate47 : State := ⟨13363711,[16381, 26161, 524287, 4194271, 6152191, 7995391, 13363711],0,4966068469342566481855593509679196981277289944232505308246929016832579275325440,2484169854931820376162884450705006813327576102977043674770228150406312125318935⟩
theorem qchecked47 : QuickCertified qstate47 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate47 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked47
