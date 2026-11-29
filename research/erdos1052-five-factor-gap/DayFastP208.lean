import DayFastP207

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate624 : State := ⟨1048573,[31, 43, 127, 9343, 131071, 210943, 262111, 1048573],1,4705095740139796182286578563320775515317544571993283624960,2353624112806117760099756463487095422688782989004720649655⟩
private def qstop624 (s : State) := decide (s ∈ [qstate623])
private theorem qsaved624 (s : State) (h : qstop624 s=true) : QuickCertified s := by
  simp only [qstop624, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked623
theorem qchecked624 : QuickCertified qstate624 := quickReplay qstop624 qsaved624 44 qstate624 (by decide +kernel)

def qstate625 : State := ⟨524287,[31, 43, 127, 9343, 131071, 210943, 262111, 524287],1,4487137522139397107201378789976458996043717059543040,2244597288701995721899912036154941451562059092695235⟩
private def qstop625 (s : State) := decide (s ∈ [qstate622,qstate624])
private theorem qsaved625 (s : State) (h : qstop625 s=true) : QuickCertified s := by
  simp only [qstop625, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked622
  · subst s; exact qchecked624
theorem qchecked625 : QuickCertified qstate625 := quickReplay qstop625 qsaved625 44 qstate625 (by decide +kernel)

def qstate626 : State := ⟨524221,[31, 43, 127, 9343, 131071, 210943, 524221],1,4486572658788602886831896194532469344757136238837760,2244314727011443921611815260544662680324543960906505⟩
theorem qchecked626 : QuickCertified qstate626 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate626 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked626
