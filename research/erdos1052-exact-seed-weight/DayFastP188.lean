import DayFastP187

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate564 : State := ⟨1048447,[127, 9343, 131071, 507901, 524287, 566911, 1048447],1,6221704848013179995543986835494439106257834893258847832212766720,3112278330222045525007451931059325276729193796102798039933921065⟩
private def qstop564 (s : State) := decide (s ∈ [qstate563])
private theorem qsaved564 (s : State) (h : qstop564 s=true) : QuickCertified s := by
  simp only [qstop564, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked563
theorem qchecked564 : QuickCertified qstate564 := quickReplay qstop564 qsaved564 44 qstate564 (by decide +kernel)

def qstate565 : State := ⟨780287,[43, 103, 8191, 9343, 131071, 507901, 524287, 780287],0,8167737792012597443525729866859930009682451552483525263360,4085746666790161210455904730006945779843253036508896832215⟩
theorem qchecked565 : QuickCertified qstate565 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate565 (by decide +kernel)

def qstate566 : State := ⟨786431,[103, 8191, 9343, 131071, 507901, 524287, 699007, 786431],0,5754269287326379050133198999961223010981403308143273350340280320,2878453466615828803417242093777583940116373508933067353566097065⟩
theorem qchecked566 : QuickCertified qstate566 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate566 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked566
