import DayFastP127

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate384 : State := ⟨6143,[43, 73, 1663, 1951, 6143],0,1433987627780776250688059473920,717477051665186862267571257905⟩
private def qstop384 (s : State) := decide (s ∈ [qstate383])
private theorem qsaved384 (s : State) (h : qstop384 s=true) : QuickCertified s := by
  simp only [qstop384, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked383
theorem qchecked384 : QuickCertified qstate384 := quickReplay qstop384 qsaved384 44 qstate384 (by decide +kernel)

def qstate385 : State := ⟨36457951,[5503, 524287, 2096893, 3405823, 4194271, 36457951],1,12923617644165816218451980725720566316619269268249275555553889282142501100731760640,6464763482574325165051804668718471996972554802764153406142973918848577933755563285⟩
theorem qchecked385 : QuickCertified qstate385 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate385 (by decide +kernel)

def qstate386 : State := ⟨33554167,[73, 5503, 15607, 524287, 2096893, 3405823, 33554167],1,11894284067303177568807552909269006751750184789975949770007611344334670303865077760,5949861348757654990003437590487717901953420209177429225337983825522439033991490845⟩
theorem qchecked386 : QuickCertified qstate386 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate386 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked386
