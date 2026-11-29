import DayFastP079
import DayFastP080
import DayFastP082
import DayFastP084

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate255 : State := ⟨75181,[31, 751, 1117, 16381, 75181],0,30684190889740899012533043546570636530810880,15349325224548710054052031198702516548319145⟩
private def qstop255 (s : State) := decide (s ∈ [qstate241,qstate248,qstate253,qstate254])
private theorem qsaved255 (s : State) (h : qstop255 s=true) : QuickCertified s := by
  simp only [qstop255, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst s; exact qchecked241
  · subst s; exact qchecked248
  · subst s; exact qchecked253
  · subst s; exact qchecked254
theorem qchecked255 : QuickCertified qstate255 := quickReplay qstop255 qsaved255 44 qstate255 (by decide +kernel)

def qstate256 : State := ⟨16381,[31, 37, 127, 751, 1117, 16381],0,10856888288088670666996221235691520,5431218950746430762961819267483995⟩
private def qstop256 (s : State) := decide (s ∈ [qstate240,qstate255])
private theorem qsaved256 (s : State) (h : qstop256 s=true) : QuickCertified s := by
  simp only [qstop256, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked240
  · subst s; exact qchecked255
theorem qchecked256 : QuickCertified qstate256 := quickReplay qstop256 qsaved256 44 qstate256 (by decide +kernel)

def qstate257 : State := ⟨1117,[31, 37, 127, 751, 1117],0,80899996710082655111086080,40478086559009761555238345⟩
private def qstop257 (s : State) := decide (s ∈ [qstate238,qstate256])
private theorem qsaved257 (s : State) (h : qstop257 s=true) : QuickCertified s := by
  simp only [qstop257, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked238
  · subst s; exact qchecked256
theorem qchecked257 : QuickCertified qstate257 := quickReplay qstop257 qsaved257 44 qstate257 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked257
