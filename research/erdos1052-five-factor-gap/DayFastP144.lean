import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate432 : State := ⟨131071,[13, 73, 1031, 1951, 131071],0,18972759382945655009103556116480,9490749887024194182587525877545⟩
theorem qchecked432 : QuickCertified qstate432 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate432 (by decide +kernel)

def qstate433 : State := ⟨149503,[1117, 15607, 131071, 149503],1,47961490807145126985318707262950882672640,23991885171123218722871228397153531159115⟩
theorem qchecked433 : QuickCertified qstate433 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate433 (by decide +kernel)

def qstate434 : State := ⟨15607,[73, 1117, 15607],1,2447540772652438598611925729280,1224356394461093018522659617355⟩
private def qstop434 (s : State) := decide (s ∈ [qstate433])
private theorem qsaved434 (s : State) (h : qstop434 s=true) : QuickCertified s := by
  simp only [qstop434, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked433
theorem qchecked434 : QuickCertified qstate434 := quickReplay qstop434 qsaved434 44 qstate434 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked434
