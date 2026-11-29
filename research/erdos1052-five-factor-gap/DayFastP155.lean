import DayFastP147
import DayFastP148
import DayFastP149
import DayFastP154

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate465 : State := ⟨63977,[73, 103, 127, 8191, 63977],0,86229014193591598416620519518371840,43134949907674454353735592587200995⟩
private def qstop465 (s : State) := decide (s ∈ [qstate464])
private theorem qsaved465 (s : State) (h : qstop465 s=true) : QuickCertified s := by
  simp only [qstop465, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  subst s; exact qchecked464
theorem qchecked465 : QuickCertified qstate465 := quickReplay qstop465 qsaved465 44 qstate465 (by decide +kernel)

def qstate466 : State := ⟨10663,[73, 103, 127, 8191, 10663],1,1347791650154609372231400161280,674225892237436177903552723435⟩
private def qstop466 (s : State) := decide (s ∈ [qstate441,qstate442,qstate444,qstate448,qstate462,qstate465])
private theorem qsaved466 (s : State) (h : qstop466 s=true) : QuickCertified s := by
  simp only [qstop466, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst s; exact qchecked441
  · subst s; exact qchecked442
  · subst s; exact qchecked444
  · subst s; exact qchecked448
  · subst s; exact qchecked462
  · subst s; exact qchecked465
theorem qchecked466 : QuickCertified qstate466 := quickReplay qstop466 qsaved466 44 qstate466 (by decide +kernel)

def qstate467 : State := ⟨524287,[31, 43, 103, 127, 8191, 9343, 131071, 524287],1,81155003117029920573146869302931677511680,40596450987232959588922545668080078468195⟩
theorem qchecked467 : QuickCertified qstate467 := quickReplay (fun _ => false) (by intro s h; contradiction) 44 qstate467 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked467
