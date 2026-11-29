import DayFastP222

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate669 : State := ⟨4194271,[43, 103, 127, 9343, 253951, 524287, 3145327, 4194271],0,53448760250543016513297708192826993952996624937773569335455907840,26736604071711428447961225103016758713021308406248473831792014395⟩
private def qstop669 (s : State) := decide (s ∈ [qstate668])
private theorem qsaved669 (s : State) (h : qstop669 s=true) : QuickCertified s := by
  simp only [qstop669, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked668
theorem qchecked669 : QuickCertified qstate669 := quickReplay qstop669 qsaved669 44 qstate669 (by decide +kernel)

def qstate670 : State := ⟨11184127,[103, 9343, 131071, 524287, 3145327, 8126431, 11184127],0,1158198716834019320363229148993225981505887409830507012412533223058309120,579364258157917197524490324200361950322389233729765052529985416176026565⟩
theorem qchecked670 : QuickCertified qstate670 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate670 (by decide +kernel)

def qstate671 : State := ⟨3145327,[43, 103, 127, 9343, 131071, 253951, 524287, 3145327],0,12743274697144824301642265497523049042359824288404178206720,6374553306572567306204397642168748445920949887655917758245⟩
private def qstop671 (s : State) := decide (s ∈ [qstate669,qstate670])
private theorem qsaved671 (s : State) (h : qstop671 s=true) : QuickCertified s := by
  simp only [qstop671, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked669
  · subst s; exact qchecked670
theorem qchecked671 : QuickCertified qstate671 := quickReplay qstop671 qsaved671 44 qstate671 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked671
