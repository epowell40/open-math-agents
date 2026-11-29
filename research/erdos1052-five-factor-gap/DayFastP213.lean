import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate639 : State := ⟨524287,[31, 43, 103, 9343, 131071, 195071, 262111, 524287],0,4149513096929879363698362424711239993914214076907520,2075706886241245300705582744176296837997290402009795⟩
theorem qchecked639 : QuickCertified qstate639 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate639 (by decide +kernel)

def qstate640 : State := ⟨262111,[31, 43, 103, 9343, 131071, 195071, 262111],0,7914568132266768195530629014418106067493847040,3959104242983795708658774190808272640743124285⟩
private def qstop640 (s : State) := decide (s ∈ [qstate639])
private theorem qsaved640 (s : State) (h : qstop640 s=true) : QuickCertified s := by
  simp only [qstop640, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked639
theorem qchecked640 : QuickCertified qstate640 := quickReplay qstop640 qsaved640 44 qstate640 (by decide +kernel)

def qstate641 : State := ⟨262127,[31, 103, 8191, 9343, 131071, 262127],0,40575024904367101707454381097104787374080,20296947870022361794523801140094693800595⟩
theorem qchecked641 : QuickCertified qstate641 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate641 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked641
