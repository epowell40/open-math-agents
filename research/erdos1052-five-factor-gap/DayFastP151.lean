import DayFastP150

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate453 : State := ⟨210943,[73, 127, 8191, 85303, 131071, 210943],1,3178844331713579998492858579992956880719708160,1590162336239755475397338275388822291843287165⟩
private def qstop453 (s : State) := decide (s ∈ [qstate452])
private theorem qsaved453 (s : State) (h : qstop453 s=true) : QuickCertified s := by
  simp only [qstop453, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked452
theorem qchecked453 : QuickCertified qstate453 := quickReplay qstop453 qsaved453 44 qstate453 (by decide +kernel)

def qstate454 : State := ⟨33554167,[127, 85303, 240607, 524221, 6291437, 33554167],0,242513703494336524554240958787111477956874468841673226796844792607917451344311895122247680,121312297026628264138194278939061430746234215052895543615936506690385895601775240387415465⟩
theorem qchecked454 : QuickCertified qstate454 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate454 (by decide +kernel)

def qstate455 : State := ⟨1048573,[127, 85303, 131071, 240607, 524221, 1048573],1,273894490883454216204898664538741176597877184588000484424597802844160,137009923755675194331757165240210567466521578161794290302101048918885⟩
private def qstop455 (s : State) := decide (s ∈ [qstate454])
private theorem qsaved455 (s : State) (h : qstop455 s=true) : QuickCertified s := by
  simp only [qstop455, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked454
theorem qchecked455 : QuickCertified qstate455 := quickReplay qstop455 qsaved455 44 qstate455 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked455
