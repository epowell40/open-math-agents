import DayFastP282
import DayFastP284

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate855 : State := ⟨25111,[31, 103, 127, 16381, 25111],1,51993715010864360765171619782983680,26009406113697678966642488778933295⟩
private def qstop855 (s : State) := decide (s ∈ [qstate848,qstate853,qstate854])
private theorem qsaved855 (s : State) (h : qstop855 s=true) : QuickCertified s := by
  simp only [qstop855, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst s; exact qchecked848
  · subst s; exact qchecked853
  · subst s; exact qchecked854
theorem qchecked855 : QuickCertified qstate855 := quickReplay qstop855 qsaved855 44 qstate855 (by decide +kernel)

def qstate856 : State := ⟨39551,[31, 43, 73, 127, 16381, 39551],0,81891343425840522339282729597665280,40966031667510529282373345294715095⟩
theorem qchecked856 : QuickCertified qstate856 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate856 (by decide +kernel)

def qstate857 : State := ⟨524287,[43, 73, 127, 16381, 131071, 306511, 524287],0,835501129629168787455841864348199852074451431587840,417941689668907560231473633793653026380942923184755⟩
theorem qchecked857 : QuickCertified qstate857 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate857 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked857
