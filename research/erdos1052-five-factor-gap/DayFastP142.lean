import DayFastP140
import DayFastP141

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate426 : State := ⟨524287,[1663, 1951, 12553, 131071, 262111, 524287],1,2714277988377097052570899248081607466362477076325335040,1357766322459129500434127918102337010908315623395043395⟩
theorem qchecked426 : QuickCertified qstate426 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate426 (by decide +kernel)

def qstate427 : State := ⟨524287,[1663, 1951, 12553, 131071, 524221, 524287],1,1422884235623018571092821945627836429231470457905419785338880,711769619325847325847078971355525210195368124411773043570295⟩
theorem qchecked427 : QuickCertified qstate427 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate427 (by decide +kernel)

def qstate428 : State := ⟨131071,[1663, 1951, 8191, 12553, 131071],1,19751382653995692028250244624634271854755840,9880312838285322512812081419307901440011235⟩
private def qstop428 (s : State) := decide (s ∈ [qstate421,qstate425,qstate426,qstate427])
private theorem qsaved428 (s : State) (h : qstop428 s=true) : QuickCertified s := by
  simp only [qstop428, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked421
  · subst s; exact qchecked425
  · subst s; exact qchecked426
  · subst s; exact qchecked427
theorem qchecked428 : QuickCertified qstate428 := quickReplay qstop428 qsaved428 44 qstate428 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked428
