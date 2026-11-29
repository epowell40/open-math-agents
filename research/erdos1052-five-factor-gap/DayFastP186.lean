import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate558 : State := ⟨2147483647,[103, 127, 131071, 507901, 1048447, 306151423, 1082128351, 2147477503, 2147483647],0,314155636812849651706533808597218110730760180187102796395432502289204540755394645464516110157684570208784948920320,157149641863240452668732695286149735267484216327111822796802318232983373280919150432494142802920303382121378192155⟩
theorem qchecked558 : QuickCertified qstate558 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate558 (by decide +kernel)

def qstate559 : State := ⟨1082128351,[103, 127, 131071, 507901, 1048447, 1048573, 306151423, 1082128351],0,68121839684358420856159028895564201624922413689110183496247624433785515069973247739774852136960,34076494148056804100189617462896939574124368115757781032730476689281169201550089958249453916955⟩
private def qstop559 (s : State) := decide (s ∈ [qstate558])
private theorem qsaved559 (s : State) (h : qstop559 s=true) : QuickCertified s := by
  simp only [qstop559, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked558
theorem qchecked559 : QuickCertified qstate559 := quickReplay qstop559 qsaved559 44 qstate559 (by decide +kernel)

def qstate560 : State := ⟨33816511,[103, 127, 9343, 131071, 507901, 1048447, 1048573, 33816511],0,205622818747687522886273204940074682239353111867029805448980714268726415851520,102858420171725886262328919360555819742767337817983239209670530900777491579835⟩
private def qstop560 (s : State) := decide (s ∈ [qstate559])
private theorem qsaved560 (s : State) (h : qstop560 s=true) : QuickCertified s := by
  simp only [qstop560, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked559
theorem qchecked560 : QuickCertified qstate560 := quickReplay qstop560 qsaved560 44 qstate560 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked560
