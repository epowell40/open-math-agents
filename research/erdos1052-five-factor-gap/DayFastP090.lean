import DayFastP088
import DayFastP089

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate270 : State := ⟨8191,[31, 3301, 6007, 6361, 8191],0,238066055952688056136210350045416789114880,119095663572747203957936115047072669694845⟩
private def qstop270 (s : State) := decide (s ∈ [qstate269])
private theorem qsaved270 (s : State) (h : qstop270 s=true) : QuickCertified s := by
  simp only [qstop270, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked269
theorem qchecked270 : QuickCertified qstate270 := quickReplay qstop270 qsaved270 44 qstate270 (by decide +kernel)

def qstate271 : State := ⟨3301,[31, 751, 3181, 3301],0,760298169081356792733986979840,380518691879353070747816197085⟩
private def qstop271 (s : State) := decide (s ∈ [qstate266,qstate270])
private theorem qsaved271 (s : State) (h : qstop271 s=true) : QuickCertified s := by
  simp only [qstop271, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked266
  · subst s; exact qchecked270
theorem qchecked271 : QuickCertified qstate271 := quickReplay qstop271 qsaved271 44 qstate271 (by decide +kernel)

def qstate272 : State := ⟨13520383,[37, 3967, 5503, 6007, 16381, 131071, 13520383],0,196904259612077864217739969804467350765646741848922493833707520,98497153549358397376641596094802370570801577772650795790449395⟩
theorem qchecked272 : QuickCertified qstate272 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate272 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked272
