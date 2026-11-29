import DayFastP313
import DayFastP316

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate951 : State := ⟨253951,[73, 5503, 52321, 253951],1,29518754012298677685058315102678910238720,14766205509490376319824615845107228431635⟩
theorem qchecked951 : QuickCertified qstate951 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate951 (by decide +kernel)

def qstate952 : State := ⟨26161,[31, 73, 5503, 26161],1,2221580465684531905009947770880,1111329762039051100984029276685⟩
private def qstop952 (s : State) := decide (s ∈ [qstate949,qstate950,qstate951])
private theorem qsaved952 (s : State) (h : qstop952 s=true) : QuickCertified s := by
  simp only [qstop952, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked949
  · subst s; exact qchecked950
  · subst s; exact qchecked951
theorem qchecked952 : QuickCertified qstate952 := quickReplay qstop952 qsaved952 44 qstate952 (by decide +kernel)

def qstate953 : State := ⟨5503,[31, 73, 103, 127, 5503],1,84916308603491013875466240,42480400674249879629373085⟩
private def qstop953 (s : State) := decide (s ∈ [qstate939,qstate948,qstate952])
private theorem qsaved953 (s : State) (h : qstop953 s=true) : QuickCertified s := by
  simp only [qstop953, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked939
  · subst s; exact qchecked948
  · subst s; exact qchecked952
theorem qchecked953 : QuickCertified qstate953 := quickReplay qstop953 qsaved953 44 qstate953 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked953
