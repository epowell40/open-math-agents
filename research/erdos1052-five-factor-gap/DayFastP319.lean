import DayFastP318

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate957 : State := ⟨9343,[31, 43, 103, 127, 9343],1,144160244838484744486256640,72123275213432059854121885⟩
private def qstop957 (s : State) := decide (s ∈ [qstate956])
private theorem qsaved957 (s : State) (h : qstop957 s=true) : QuickCertified s := by
  simp only [qstop957, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked956
theorem qchecked957 : QuickCertified qstate957 := quickReplay qstop957 qsaved957 44 qstate957 (by decide +kernel)

def qstate958 : State := ⟨253951,[127, 6277, 13183, 131071, 253951],1,42505267230854381808366745027249208033280,21262386701803566610921811419732501152145⟩
theorem qchecked958 : QuickCertified qstate958 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate958 (by decide +kernel)

def qstate959 : State := ⟨131071,[31, 127, 6277, 13183, 131071],1,167375201734400129978762699357552640,83726335796289703962267569018166895⟩
private def qstop959 (s : State) := decide (s ∈ [qstate958])
private theorem qsaved959 (s : State) (h : qstop959 s=true) : QuickCertified s := by
  simp only [qstop959, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked958
theorem qchecked959 : QuickCertified qstate959 := quickReplay qstop959 qsaved959 44 qstate959 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked959
