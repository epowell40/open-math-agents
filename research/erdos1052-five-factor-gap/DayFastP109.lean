import DayFastP108

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate327 : State := ⟨131071,[487, 1663, 8221, 16381, 18793, 131071],0,2735169185279779042932800748860412014243067937347946414080,1368215765066651785939321298412143191785446981841802086635⟩
theorem qchecked327 : QuickCertified qstate327 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate327 (by decide +kernel)

def qstate328 : State := ⟨150343,[487, 1663, 8221, 16381, 150343],0,3137331207212090304799568144124372740702513168126218076160,1569391114490738832033595394611903806964160306940833983955⟩
theorem qchecked328 : QuickCertified qstate328 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate328 (by decide +kernel)

def qstate329 : State := ⟨8191,[37, 127, 487, 1663, 4111, 8191],0,877152714010588483603580277416263680,438932337866962857622057089115363985⟩
private def qstop329 (s : State) := decide (s ∈ [qstate326,qstate327,qstate328])
private theorem qsaved329 (s : State) (h : qstop329 s=true) : QuickCertified s := by
  simp only [qstop329, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked326
  · subst s; exact qchecked327
  · subst s; exact qchecked328
theorem qchecked329 : QuickCertified qstate329 := quickReplay qstop329 qsaved329 44 qstate329 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked329
