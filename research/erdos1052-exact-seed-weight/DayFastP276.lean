import DayFastP275

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate828 : State := ⟨524287,[127, 8191, 9887, 100447, 131071, 253951, 524287],0,2190704791971120624062790108792071728138056955330560,1095855146349767729247087795788446485037488376363235⟩
private def qstop828 (s : State) := decide (s ∈ [qstate827])
private theorem qsaved828 (s : State) (h : qstop828 s=true) : QuickCertified s := by
  simp only [qstop828, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked827
theorem qchecked828 : QuickCertified qstate828 := quickReplay qstop828 qsaved828 44 qstate828 (by decide +kernel)

def qstate829 : State := ⟨100447,[31, 127, 8191, 9887, 100447],0,125531401300800097484072024518164480,62795355300516898027730410952107805⟩
private def qstop829 (s : State) := decide (s ∈ [qstate828])
private theorem qsaved829 (s : State) (h : qstop829 s=true) : QuickCertified s := by
  simp only [qstop829, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked828
theorem qchecked829 : QuickCertified qstate829 := quickReplay qstop829 qsaved829 44 qstate829 (by decide +kernel)

def qstate830 : State := ⟨2147483647,[31, 43, 9887, 74167, 1048447, 4194271, 2147477503, 2147483647],0,135446739523285386295555181019920409688332812538877632601195465320170646227952599040,67754336112658902034990988428091953748592303832642876815586155248858403811702855985⟩
theorem qchecked830 : QuickCertified qstate830 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate830 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked830
