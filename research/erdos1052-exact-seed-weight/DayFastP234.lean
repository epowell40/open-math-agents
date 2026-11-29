import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate702 : State := ⟨1048573,[31, 103, 9343, 131063, 131071, 1048447, 1048573],0,11693504780144156683009862955534627619454995862100419543040,5849426996985160298252352205381519137892878643935514968335⟩
theorem qchecked702 : QuickCertified qstate702 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate702 (by decide +kernel)

def qstate703 : State := ⟨131071,[31, 103, 8191, 9343, 131063, 131071],0,20287512452183550853727190548552393687040,10148435219144692473021371124776275826555⟩
private def qstop703 (s : State) := decide (s ∈ [qstate702])
private theorem qsaved703 (s : State) (h : qstop703 s=true) : QuickCertified s := by
  simp only [qstop703, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked702
theorem qchecked703 : QuickCertified qstate703 := quickReplay qstop703 qsaved703 44 qstate703 (by decide +kernel)

def qstate704 : State := ⟨253951,[103, 8191, 9343, 131063, 253951],0,39307055376105629779096431687820262768640,19662665824911794357380734247148949976955⟩
theorem qchecked704 : QuickCertified qstate704 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate704 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked704
