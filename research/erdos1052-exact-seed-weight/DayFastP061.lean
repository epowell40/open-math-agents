import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate183 : State := ⟨8126431,[1663, 5503, 16381, 18793, 524287, 6152191, 8126431],0,104568605730066121792232936290559579235673593354579660435321871946219520,52308217317801343176735322325188249758219142919083351170223893489230555⟩
theorem qchecked183 : QuickCertified qstate183 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate183 (by decide +kernel)

def qstate184 : State := ⟨253951,[751, 1663, 5503, 16381, 18793, 253951],0,3989345161720463895349594308628900212427339239260160,1995589305542224926160672628498573309055134350584965⟩
private def qstop184 (s : State) := decide (s ∈ [qstate183])
private theorem qsaved184 (s : State) (h : qstop184 s=true) : QuickCertified s := by
  simp only [qstop184, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked183
theorem qchecked184 : QuickCertified qstate184 := quickReplay qstop184 qsaved184 44 qstate184 (by decide +kernel)

def qstate185 : State := ⟨75181,[1663, 5503, 6007, 8191, 63487, 75181],0,5852740491129175612253979619650307766702438476677120,2927722458226406898483593230109307131029482919981385⟩
theorem qchecked185 : QuickCertified qstate185 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate185 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked185
