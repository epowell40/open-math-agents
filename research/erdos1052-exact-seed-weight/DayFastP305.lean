import DayFastP298
import DayFastP299
import DayFastP300
import DayFastP302
import DayFastP304

namespace OMA.FiveFactorGap.Search
open scoped BigOperators
set_option maxRecDepth 64000
set_option maxHeartbeats 180000000

def qstate915 : State := ⟨253951,[43, 73, 16381, 52321, 253951],1,719741362946198233059163264017988327487569920,360036666397570152674710201783013639781242695⟩
private def qstop915 (s : State) := decide (s ∈ [qstate912,qstate914])
private theorem qsaved915 (s : State) (h : qstop915 s=true) : QuickCertified s := by
  simp only [qstop915, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked912
  · subst s; exact qchecked914
theorem qchecked915 : QuickCertified qstate915 := quickReplay qstop915 qsaved915 44 qstate915 (by decide +kernel)

def qstate916 : State := ⟨52321,[31, 43, 73, 16381, 52321],1,2834163003032849645047738407328898088960,1417740691698674754872830592448990709945⟩
private def qstop916 (s : State) := decide (s ∈ [qstate906,qstate915])
private theorem qsaved916 (s : State) (h : qstop916 s=true) : QuickCertified s := by
  simp only [qstop916, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst s; exact qchecked906
  · subst s; exact qchecked915
theorem qchecked916 : QuickCertified qstate916 := quickReplay qstop916 qsaved916 44 qstate916 (by decide +kernel)

def qstate917 : State := ⟨26161,[31, 43, 73, 16381, 26161],1,54167711536884095505671388848455680,27096972376267172930043970727795545⟩
private def qstop917 (s : State) := decide (s ∈ [qstate894,qstate898,qstate899,qstate902,qstate916])
private theorem qsaved917 (s : State) (h : qstop917 s=true) : QuickCertified s := by
  simp only [qstop917, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst s; exact qchecked894
  · subst s; exact qchecked898
  · subst s; exact qchecked899
  · subst s; exact qchecked902
  · subst s; exact qchecked916
theorem qchecked917 : QuickCertified qstate917 := quickReplay qstop917 qsaved917 44 qstate917 (by decide +kernel)

end OMA.FiveFactorGap.Search
#print axioms OMA.FiveFactorGap.Search.qchecked917
