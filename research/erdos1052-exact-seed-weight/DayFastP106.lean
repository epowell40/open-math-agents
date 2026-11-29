import DayFastP104
import DayFastP105

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate318 : State := ⟨1048573,[127, 1663, 6361, 15583, 16381, 24481, 131071, 1048573],0,1017674282388809362825331222848099847489642344246509006729288325015939249837776568320,509070138151381617448814586175386553658865034019386122500754684130336208913619184045⟩
private def qstop318 (s : State) := decide (s ∈ [qstate316,qstate317])
private theorem qsaved318 (s : State) (h : qstop318 s=true) : QuickCertified s := by
  simp only [qstop318, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked316
  · subst s; exact qchecked317
theorem qchecked318 : QuickCertified qstate318 := quickReplay qstop318 qsaved318 44 qstate318 (by decide +kernel)

def qstate319 : State := ⟨524287,[127, 1663, 6361, 15583, 16381, 24481, 131071, 524287],0,970531676723635492416683250631905661869970401942551509697253913425222492487680,485488504998108493589682917808666209847921922478822287528626699457583028471665⟩
private def qstop319 (s : State) := decide (s ∈ [qstate314,qstate315,qstate318])
private theorem qsaved319 (s : State) (h : qstop319 s=true) : QuickCertified s := by
  simp only [qstop319, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked314
  · subst s; exact qchecked315
  · subst s; exact qchecked318
theorem qchecked319 : QuickCertified qstate319 := quickReplay qstop319 qsaved319 44 qstate319 (by decide +kernel)

def qstate320 : State := ⟨12241,[127, 487, 1663, 6361, 8191, 12241],0,2259628876341922507350146417776895425445905288585543680,1130531361708860697011592770595116320293270477960569915⟩
private def qstop320 (s : State) := decide (s ∈ [qstate319])
private theorem qsaved320 (s : State) (h : qstop320 s=true) : QuickCertified s := by
  simp only [qstop320, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked319
theorem qchecked320 : QuickCertified qstate320 := quickReplay qstop320 qsaved320 44 qstate320 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked320
