import DayFastP130

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate393 : State := ⟨499423,[73, 1663, 5503, 8191, 131071, 499423],1,10751997569273192963990877587918110328534870261760,5378467151979422370777320879225542406666415478105⟩
private def qstop393 (s : State) := decide (s ∈ [qstate392])
private theorem qsaved393 (s : State) (h : qstop393 s=true) : QuickCertified s := by
  simp only [qstop393, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked392
theorem qchecked393 : QuickCertified qstate393 := quickReplay qstop393 qsaved393 44 qstate393 (by decide +kernel)

def qstate394 : State := ⟨131071,[73, 1663, 5503, 8191, 15607, 131071],1,21528796311897692069245526021813349635850240,10769362147877495371213021585360590935272135⟩
private def qstop394 (s : State) := decide (s ∈ [qstate391,qstate393])
private theorem qsaved394 (s : State) (h : qstop394 s=true) : QuickCertified s := by
  simp only [qstop394, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked391
  · subst s; exact qchecked393
theorem qchecked394 : QuickCertified qstate394 := quickReplay qstop394 qsaved394 44 qstate394 (by decide +kernel)

def qstate395 : State := ⟨149503,[1663, 5503, 8191, 15607, 149503],1,24556283293258305016483178118630851928391680,12283815254283016002643302989037730898490055⟩
theorem qchecked395 : QuickCertified qstate395 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate395 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked395
