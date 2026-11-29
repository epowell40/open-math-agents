import DayFastP000
import DayFastP006
import DayFastP007
import DayFastP012
import DayFastP013
import DayFastP021

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate66 : State := ⟨16381,[43, 61, 103, 127, 607, 751, 16381],0,1001863551793856865270721066586603520,501185115565261038534667909888078055⟩
private def qstop66 (s : State) := decide (s ∈ [qstate40,qstate65])
private theorem qsaved66 (s : State) (h : qstop66 s=true) : QuickCertified s := by
  simp only [qstop66, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked40
  · subst s; exact qchecked65
theorem qchecked66 : QuickCertified qstate66 := quickReplay qstop66 qsaved66 44 qstate66 (by decide +kernel)

def qstate67 : State := ⟨8191,[43, 61, 103, 127, 607, 751, 8191],0,61156363801358617096247165583360,30595514044640805722157860319155⟩
private def qstop67 (s : State) := decide (s ∈ [qstate2,qstate18,qstate19,qstate22,qstate38,qstate66])
private theorem qsaved67 (s : State) (h : qstop67 s=true) : QuickCertified s := by
  simp only [qstop67, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst s; exact qchecked2
  · subst s; exact qchecked18
  · subst s; exact qchecked19
  · subst s; exact qchecked22
  · subst s; exact qchecked38
  · subst s; exact qchecked66
theorem qchecked67 : QuickCertified qstate67 := quickReplay qstop67 qsaved67 44 qstate67 (by decide +kernel)

def qstate68 : State := ⟨131071,[103, 127, 607, 751, 5503, 31231, 131071],0,168205371048946463034264849298387925729280,84142002652727233794649971558244937464115⟩
theorem qchecked68 : QuickCertified qstate68 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate68 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked68
