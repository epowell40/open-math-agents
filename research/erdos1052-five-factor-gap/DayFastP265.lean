import DayFastP264

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate795 : State := ⟨1048573,[31, 127, 8191, 13183, 25111, 131071, 1048573],1,3015157833680283199523290589739449213841769223946240,1508268463624667594595246649383387798217107977826385⟩
private def qstop795 (s : State) := decide (s ∈ [qstate794])
private theorem qsaved795 (s : State) (h : qstop795 s=true) : QuickCertified s := by
  simp only [qstop795, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked794
theorem qchecked795 : QuickCertified qstate795 := quickReplay qstop795 qsaved795 44 qstate795 (by decide +kernel)

def qstate796 : State := ⟨524287,[31, 127, 8191, 13183, 25111, 131071, 524287],1,2875484070442604145747739873141475197593845760,1438401011302663328728897892071784986087862245⟩
private def qstop796 (s : State) := decide (s ∈ [qstate793,qstate795])
private theorem qsaved796 (s : State) (h : qstop796 s=true) : QuickCertified s := by
  simp only [qstop796, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked793
  · subst s; exact qchecked795
theorem qchecked796 : QuickCertified qstate796 := quickReplay qstop796 qsaved796 44 qstate796 (by decide +kernel)

def qstate797 : State := ⟨1048447,[31, 127, 13183, 25111, 131071, 786431, 1048447],0,4522193284031111147101389561773150081950308599070720,2262132275872661864050178037292663944350023540727195⟩
theorem qchecked797 : QuickCertified qstate797 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate797 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked797
