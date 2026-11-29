import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate402 : State := ⟨127860223,[73, 1663, 16381, 1048573, 33810431, 67108351, 127860223],0,899991505193026259849175114697908205913514531854235028207271975144077892551610204160,450201516240061919008438975014416784711170059339120472055335558847685764246387504455⟩
theorem qchecked402 : QuickCertified qstate402 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate402 (by decide +kernel)

def qstate403 : State := ⟨33810431,[73, 1663, 16381, 131071, 249727, 1048573, 33810431],0,104888137924298413290388201686149376255064909191769726269626693713920,52468050564492915720567995970782022058737085913546644378852648491335⟩
private def qstop403 (s : State) := decide (s ∈ [qstate402])
private theorem qsaved403 (s : State) (h : qstop403 s=true) : QuickCertified s := by
  simp only [qstop403, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked402
theorem qchecked403 : QuickCertified qstate403 := quickReplay qstop403 qsaved403 44 qstate403 (by decide +kernel)

def qstate404 : State := ⟨38273023,[1663, 5503, 131071, 249727, 1048573, 33548287, 38273023],1,3983261292102900196175640587470902965810480014226331617109828679823492382720,1992541325574613330765842037098928157275840351481940399321683486863361369785⟩
theorem qchecked404 : QuickCertified qstate404 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate404 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked404
