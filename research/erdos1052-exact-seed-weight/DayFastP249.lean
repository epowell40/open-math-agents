import DayFastP244
import DayFastP248

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate747 : State := ⟨524287,[73, 127, 13183, 33023, 131071, 253951, 524221, 524287],0,131951133013114110769726470269743245845157435589880260916674560,66005797917867792002773095969224873020978041588114577441784585⟩
private def qstop747 (s : State) := decide (s ∈ [qstate746])
private theorem qsaved747 (s : State) (h : qstop747 s=true) : QuickCertified s := by
  simp only [qstop747, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked746
theorem qchecked747 : QuickCertified qstate747 := quickReplay qstop747 qsaved747 44 qstate747 (by decide +kernel)

def qstate748 : State := ⟨253951,[73, 127, 8191, 13183, 33023, 131071, 253951],0,1831643962679193051743423343850391735453614080,916248621550983327219456712602636916364155805⟩
private def qstop748 (s : State) := decide (s ∈ [qstate734,qstate747])
private theorem qsaved748 (s : State) (h : qstop748 s=true) : QuickCertified s := by
  simp only [qstop748, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked734
  · subst s; exact qchecked747
theorem qchecked748 : QuickCertified qstate748 := quickReplay qstop748 qsaved748 44 qstate748 (by decide +kernel)

def qstate749 : State := ⟨67631071,[149503, 1048447, 8126431, 13393927, 33554167, 67631071],0,628629081215238791547840111953224751888515363437487583911060435290896510565803764775686764327075840,314458262349821384874619753671215083847343937008156539676353179434076745786729157876924330763662845⟩
theorem qchecked749 : QuickCertified qstate749 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate749 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked749
