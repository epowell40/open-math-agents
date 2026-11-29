import DayFastP245
import DayFastP247

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate744 : State := ⟨4194271,[73, 127, 13183, 253951, 524221, 524287, 2113471, 4194271],0,1169677708821116416921913493328262650069161415520592045864386373125972951040,585106423696030164455781489043956264848426618524318109879565247116422458985⟩
private def qstop744 (s : State) := decide (s ∈ [qstate743])
private theorem qsaved744 (s : State) (h : qstop744 s=true) : QuickCertified s := by
  simp only [qstop744, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked743
theorem qchecked744 : QuickCertified qstate744 := quickReplay qstop744 qsaved744 44 qstate744 (by decide +kernel)

def qstate745 : State := ⟨8126431,[73, 127, 13183, 131071, 524221, 524287, 2113471, 8126431],0,2266258927091662802555384894783786102552918728268418419324692600512042762240,1133648011733756379921221309207956890078982586962357211059253274452117204585⟩
theorem qchecked745 : QuickCertified qstate745 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate745 (by decide +kernel)

def qstate746 : State := ⟨2113471,[73, 127, 13183, 131071, 253951, 524221, 524287, 2113471],0,278875024991492305916715342573934797282856575711015414800086015672320,139501339731273960231892857911173661608519482533274104100465908644535⟩
private def qstop746 (s : State) := decide (s ∈ [qstate736,qstate744,qstate745])
private theorem qsaved746 (s : State) (h : qstop746 s=true) : QuickCertified s := by
  simp only [qstop746, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked736
  · subst s; exact qchecked744
  · subst s; exact qchecked745
theorem qchecked746 : QuickCertified qstate746 := quickReplay qstop746 qsaved746 44 qstate746 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked746
