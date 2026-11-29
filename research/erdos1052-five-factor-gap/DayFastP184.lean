import DayFastExec

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate552 : State := ⟨8126431,[524221, 699007, 4194271, 7698631, 8126431],1,990721001695758877456613842648242035800976216877656047228029836060719495249920,495587036076111809243386499197288834609598910343961796231654334020121090897345⟩
theorem qchecked552 : QuickCertified qstate552 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate552 (by decide +kernel)

def qstate553 : State := ⟨4194271,[103, 9343, 253951, 524221, 699007, 4194271],1,15835723248953295057903474321639695437145829477344034942961582080,7921484576154020327051428236230734441258976349764010223436703145⟩
private def qstop553 (s : State) := decide (s ∈ [qstate552])
private theorem qsaved553 (s : State) (h : qstop553 s=true) : QuickCertified s := by
  simp only [qstop553, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked552
theorem qchecked553 : QuickCertified qstate553 := quickReplay qstop553 qsaved553 44 qstate553 (by decide +kernel)

def qstate554 : State := ⟨4194271,[43, 103, 127, 253951, 524221, 3587707, 4194271],0,72900486732656839803959148847585210318266317726056443373676793157386240,36466923140036595088855923703903791636110332700205677821587547048136915⟩
theorem qchecked554 : QuickCertified qstate554 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate554 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked554
