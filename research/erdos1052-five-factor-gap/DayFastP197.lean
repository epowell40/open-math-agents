import DayFastP194
import DayFastP195
import DayFastP196

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate591 : State := ⟨72564391,[127, 9343, 131071, 1048447, 16777183, 32505727, 72564391],1,180377986252128990228800356427371908256889271631580876945595676769464957670522880,90230232284489670554247309793454236109975101718341736816098276418872054786165195⟩
theorem qchecked591 : QuickCertified qstate591 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate591 (by decide +kernel)

def qstate592 : State := ⟨16777183,[43, 127, 9343, 131071, 210943, 253951, 1048447, 16777183],1,76471582297598817285378636755996005354618949065397655240053882880,38253276270589179553801642190796304467112411425422207775693101635⟩
private def qstop592 (s : State) := decide (s ∈ [qstate590,qstate591])
private theorem qsaved592 (s : State) (h : qstop592 s=true) : QuickCertified s := by
  simp only [qstop592, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked590
  · subst s; exact qchecked591
theorem qchecked592 : QuickCertified qstate592 := quickReplay qstop592 qsaved592 44 qstate592 (by decide +kernel)

def qstate593 : State := ⟨1048447,[43, 127, 9343, 131071, 210943, 253951, 524287, 1048447],1,4558070192089376696672018185888406859853176138820296376320,2280077428409118476790867822732594885989645068866579554845⟩
private def qstop593 (s : State) := decide (s ∈ [qstate584,qstate586,qstate588,qstate592])
private theorem qsaved593 (s : State) (h : qstop593 s=true) : QuickCertified s := by
  simp only [qstop593, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked584
  · subst s; exact qchecked586
  · subst s; exact qchecked588
  · subst s; exact qchecked592
theorem qchecked593 : QuickCertified qstate593 := quickReplay qstop593 qsaved593 44 qstate593 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked593
