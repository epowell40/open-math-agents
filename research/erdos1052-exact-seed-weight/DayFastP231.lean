import DayFastP229
import DayFastP230

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate693 : State := ⟨524287,[43, 127, 8191, 9343, 210943, 507901, 524287],1,16846283691432232727754651493394361901416778762813440,8427049966627252927756928426547362710306803500582185⟩
theorem qchecked693 : QuickCertified qstate693 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate693 (by decide +kernel)

def qstate694 : State := ⟨253951,[43, 127, 8191, 9343, 210943, 253951],1,63263653552899545017103992598696495677440,31646625799076540573075270856735622982755⟩
private def qstop694 (s : State) := decide (s ∈ [qstate687,qstate692,qstate693])
private theorem qsaved694 (s : State) (h : qstop694 s=true) : QuickCertified s := by
  simp only [qstop694, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked687
  · subst s; exact qchecked692
  · subst s; exact qchecked693
theorem qchecked694 : QuickCertified qstate694 := quickReplay qstop694 qsaved694 44 qstate694 (by decide +kernel)

def qstate695 : State := ⟨262111,[31, 43, 127, 9343, 210943, 262111],1,65296444840196594409664667764103200112640,32663500969957791566677557164688585103555⟩
theorem qchecked695 : QuickCertified qstate695 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate695 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked695
