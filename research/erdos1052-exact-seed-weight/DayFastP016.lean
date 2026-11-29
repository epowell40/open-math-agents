import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate48 : State := ⟨255852511,[43, 607, 16381, 13394431, 16777183, 33554167, 196870111, 255852511],0,141138310080306180827932162929740587932934821192488332223357626714306814041459874729602348471208789572866539520,70601423037885589971723398003975012256947215087964962912666711099448751901603942111216088116058690128110669935⟩
theorem qchecked48 : QuickCertified qstate48 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate48 (by decide +kernel)

def qstate49 : State := ⟨16777183,[43, 607, 16381, 4194271, 6152191, 7995391, 13394431, 16777183],0,83508169644644712978700162975393719304645162108889865679768924219088383439176005058560,41773178646871948936026773679779678378203536271802665338059156388825640514834648669705⟩
private def qstop49 (s : State) := decide (s ∈ [qstate48])
private theorem qsaved49 (s : State) (h : qstop49 s=true) : QuickCertified s := by
  simp only [qstop49, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked48
theorem qchecked49 : QuickCertified qstate49 := quickReplay qstop49 qsaved49 44 qstate49 (by decide +kernel)

def qstate50 : State := ⟨13394431,[43, 607, 16381, 524287, 4194271, 6152191, 7995391, 13394431],0,4977484281309945279177969495678995909244671937131396167543309068976556699811840,2489880371864093568987521545171181501578872702992073540478109846499596536250135⟩
private def qstop50 (s : State) := decide (s ∈ [qstate49])
private theorem qsaved50 (s : State) (h : qstop50 s=true) : QuickCertified s := by
  simp only [qstop50, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked49
theorem qchecked50 : QuickCertified qstate50 := quickReplay qstop50 qsaved50 44 qstate50 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked50
