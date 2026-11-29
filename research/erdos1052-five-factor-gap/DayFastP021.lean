import DayFastP020

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate63 : State := ⟨8999383,[607, 16381, 499711, 4194271, 6152191, 8999383],0,398665338934078155094110757697740242066832060546893692024726960744693760,199423833627567641377243773432238540481442980759988006534301721764554065⟩
theorem qchecked63 : QuickCertified qstate63 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate63 (by decide +kernel)

def qstate64 : State := ⟨6152191,[43, 607, 16381, 26161, 499711, 4194271, 6152191],0,44299180803272552331816350729976656409686714173647184298917232640,22159722908511354764792627831512287062506727490094377196114636055⟩
private def qstop64 (s : State) := decide (s ∈ [qstate62,qstate63])
private theorem qsaved64 (s : State) (h : qstop64 s=true) : QuickCertified s := by
  simp only [qstop64, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked62
  · subst s; exact qchecked63
theorem qchecked64 : QuickCertified qstate64 := quickReplay qstop64 qsaved64 44 qstate64 (by decide +kernel)

def qstate65 : State := ⟨131071,[43, 61, 607, 751, 16381, 26161, 131071],0,3435495980011471937105114502796243276954337280,1718537915658055516188880068716774632297781705⟩
private def qstop65 (s : State) := decide (s ∈ [qstate60,qstate61,qstate64])
private theorem qsaved65 (s : State) (h : qstop65 s=true) : QuickCertified s := by
  simp only [qstop65, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked60
  · subst s; exact qchecked61
  · subst s; exact qchecked64
theorem qchecked65 : QuickCertified qstate65 := quickReplay qstop65 qsaved65 44 qstate65 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked65
