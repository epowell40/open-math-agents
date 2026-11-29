import DayFastP051

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate156 : State := ⟨37591,[43, 751, 1663, 7933, 8191, 37591],0,1167371960468225321230129116241223347077120,583955173765913175165206551875159597933905⟩
private def qstop156 (s : State) := decide (s ∈ [qstate153,qstate154,qstate155])
private theorem qsaved156 (s : State) (h : qstop156 s=true) : QuickCertified s := by
  simp only [qstop156, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked153
  · subst s; exact qchecked154
  · subst s; exact qchecked155
theorem qchecked156 : QuickCertified qstate156 := quickReplay qstop156 qsaved156 44 qstate156 (by decide +kernel)

def qstate157 : State := ⟨1048447,[37, 751, 1663, 63463, 131071, 524287, 699007, 1048447],0,99254487802778343332327552661935756643642441536116543257009192960,49650078330512134369827580351998985440571089212005366803884330945⟩
theorem qchecked157 : QuickCertified qstate157 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate157 (by decide +kernel)

def qstate158 : State := ⟨1048573,[37, 43, 127, 751, 1663, 63463, 131071, 1048447, 1048573],0,148890535291885784685371313640096571265065248883119890228974714880,74479556835997493977275213856852123312607668776278497190513692355⟩
theorem qchecked158 : QuickCertified qstate158 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate158 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked158
