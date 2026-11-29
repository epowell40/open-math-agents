import DayFastP133
import DayFastP134
import DayFastP135

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate408 : State := ⟨1048573,[73, 1663, 5503, 16381, 131071, 249727, 1048573],1,3102241873877814199191190508484167734238500980755576452546560,1551830278782690339575026297972422240306167227313566170713785⟩
private def qstop408 (s : State) := decide (s ∈ [qstate401,qstate403,qstate404,qstate405,qstate406,qstate407])
private theorem qsaved408 (s : State) (h : qstop408 s=true) : QuickCertified s := by
  simp only [qstop408, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst s; exact qchecked401
  · subst s; exact qchecked403
  · subst s; exact qchecked404
  · subst s; exact qchecked405
  · subst s; exact qchecked406
  · subst s; exact qchecked407
theorem qchecked408 : QuickCertified qstate408 := quickReplay qstop408 qsaved408 44 qstate408 (by decide +kernel)

def qstate409 : State := ⟨524287,[73, 1663, 5503, 16381, 131071, 249727, 524287],1,2958534041353127389379472033909068634391565097699901440,1479944914452966402506097618356015499451318341511336045⟩
private def qstop409 (s : State) := decide (s ∈ [qstate400,qstate408])
private theorem qsaved409 (s : State) (h : qstop409 s=true) : QuickCertified s := by
  simp only [qstop409, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked400
  · subst s; exact qchecked408
theorem qchecked409 : QuickCertified qstate409 := quickReplay qstop409 qsaved409 44 qstate409 (by decide +kernel)

def qstate410 : State := ⟨131071,[73, 1663, 1951, 5503, 16381, 131071],1,22596408327877241893796784167692612361256960,11303448538757048226811078784506429173492205⟩
private def qstop410 (s : State) := decide (s ∈ [qstate399,qstate409])
private theorem qsaved410 (s : State) (h : qstop410 s=true) : QuickCertified s := by
  simp only [qstop410, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked399
  · subst s; exact qchecked409
theorem qchecked410 : QuickCertified qstate410 := quickReplay qstop410 qsaved410 44 qstate410 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked410
