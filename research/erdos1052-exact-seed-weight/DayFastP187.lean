import DayFastP186

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate561 : State := ⟨1048447,[103, 127, 9343, 131071, 507901, 524287, 528383, 1048447],0,5798870537954031840507016856383166545638370385949994096042967040,2900763895845582605805871598344218876850160969828041327006187945⟩
private def qstop561 (s : State) := decide (s ∈ [qstate560])
private theorem qsaved561 (s : State) (h : qstop561 s=true) : QuickCertified s := by
  simp only [qstop561, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked560
theorem qchecked561 : QuickCertified qstate561 := quickReplay qstop561 qsaved561 44 qstate561 (by decide +kernel)

def qstate562 : State := ⟨6291437,[127, 9343, 131071, 507901, 566911, 1048447, 6291437],0,41044825232197313364897560606512618316674367334003772978331871597591936368640,20531796529870466585421064600505210051181775935261236889233797993419964332065⟩
theorem qchecked562 : QuickCertified qstate562 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate562 (by decide +kernel)

def qstate563 : State := ⟨1048573,[127, 9343, 131071, 507901, 566911, 1048447, 1048573],1,6523917939300572200647540452041745991405202965364003106814669650657280,3263451025555920942293638893706669883395760926360899249127631412890245⟩
private def qstop563 (s : State) := decide (s ∈ [qstate562])
private theorem qsaved563 (s : State) (h : qstop563 s=true) : QuickCertified s := by
  simp only [qstop563, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked562
theorem qchecked563 : QuickCertified qstate563 := quickReplay qstop563 qsaved563 44 qstate563 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked563
