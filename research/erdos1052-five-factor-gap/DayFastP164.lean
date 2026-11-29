import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate492 : State := ⟨3587711,[103, 131071, 253951, 262111, 524287, 699007, 3587711],0,13547325319422396396753402089629232567619758149255586598585630720,6776761792239237748472810373191668826876619647364600763786814915⟩
theorem qchecked492 : QuickCertified qstate492 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate492 (by decide +kernel)

def qstate493 : State := ⟨22368223,[262111, 524287, 4194271, 7698631, 8126431, 22368223],1,22163459334729906927837421274975993733121786912737518472183723628568352774066347704320,11086797003070533182895293533851508667555782876198924621958378586293217537170497779445⟩
theorem qchecked493 : QuickCertified qstate493 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate493 (by decide +kernel)

def qstate494 : State := ⟨8126431,[262111, 524287, 699007, 4194271, 7698631, 8126431],1,990845734320700066658730763558876812621412719791142938848597171977907265863680,495649431028586096575275270362402443303421236286804035437163631026622791500715⟩
private def qstop494 (s : State) := decide (s ∈ [qstate493])
private theorem qsaved494 (s : State) (h : qstop494 s=true) : QuickCertified s := by
  simp only [qstop494, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked493
theorem qchecked494 : QuickCertified qstate494 := quickReplay qstop494 qsaved494 44 qstate494 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked494
